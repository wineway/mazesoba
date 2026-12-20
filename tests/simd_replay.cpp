#include "../benchmarks/workload.hpp"
#include "check.hpp"

#include <filesystem>
#include <iostream>
#include <optional>

namespace {
using namespace mazesoba;
using u64 = std::uint64_t;
using u128 = uint128_t;

// Compare actual event streams independently of the timed driver's checksum.
// Rebuild the candidate from the scalar book halfway through every replay.
struct audit {
    u64 commands{}, fills{}, runs{};

    template <class P, class Q, tree_kind Tree, maker_lookup Maker>
    void replay(const bench::options& cfg, const bench::trace<order_book<2, 3, P, Q>>& input) {
        constexpr tree_options options{
            .simd_search = true, .masked_shifts = true, .split_prices = true};
        constexpr auto schedule =
            Tree == tree_kind::bplus ? prefetch_schedule::staggered : prefetch_schedule::block;
        // Restore across both the price index and order storage policies.
        using baseline = order_book<2, 3, P, Q, false, tree_kind::bplus, id_index_kind::linear,
                                    tree_options{}, maker_lookup::by_id, order_storage::flat>;
        using candidate =
            order_book<2, 3, P, Q, true, Tree, id_index_kind::grouped, options, Maker>;
        using event = std::variant<typename baseline::apply_result, typename baseline::trade>;
        const typename candidate::config params{
            cfg.orders, {bench::center - cfg.width / 2}, cfg.width};
        baseline control({cfg.orders});
        std::optional<candidate> fast(std::in_place, params);
        for (const auto& order : input.initial) {
            const auto result = control.apply(order);
            CHECK(!result.filled.value && result == fast->apply(order));
            ++commands;
        }
        std::vector<event> expected;
        expected.reserve(bench::batch_size * (bench::sweep_size + 1));
        const auto compare = [&](const auto& stream) {
            expected.clear();
            for (const auto& cmd : stream) {
                const auto result = control.apply(cmd, [&](const auto& fill) noexcept {
                    expected.emplace_back(fill);
                    ++fills;
                });
                expected.emplace_back(result);
                ++commands;
            }
            std::size_t pos = 0;
            const auto consume = [&](const auto& item) noexcept {
                CHECK(pos < expected.size() && expected[pos++] == event{item});
            };
            fast->template apply_ready<hash_mode::simd, schedule>(stream, consume, consume);
            CHECK(pos == expected.size());
            CHECK(fast->best_ask() == control.best_ask());
            CHECK(fast->best_bid() == control.best_bid());
            CHECK(fast->size() == control.size());
        };
        for (std::size_t i = 0; i < input.batches.size(); ++i) {
            if (i == input.batches.size() / 2) {
                const auto saved = control.capture();
                CHECK(fast->capture() == saved);
                fast.emplace(params);
                CHECK(fast->restore(saved) == snapshot_error::none);
                CHECK(fast->capture() == saved);
            }
            const auto& batch = input.batches[i];
            compare(batch.setup);
            compare(batch.timed);
            compare(batch.cleanup);
        }
        CHECK(fast->capture() == control.capture());
        control.visit_orders([&](const auto& order) { CHECK(fast->find(order.id) == order); });
        ++runs;
    }

    template <class P = u64, class Q = u64>
    void check(const bench::options& cfg) {
        std::cout << cfg.workload << ' ' << cfg.trace_path << ' ' << sizeof(P) * 8 << '/'
                  << sizeof(Q) * 8 << " capacity=" << cfg.orders << " width=" << cfg.width
                  << " maker=" << cfg.maker << std::endl;
        const bench::trace<order_book<2, 3, P, Q>> input(cfg);
        replay<P, Q, tree_kind::bplus, maker_lookup::home_lane>(cfg, input);
        replay<P, Q, tree_kind::btree, maker_lookup::bucket>(cfg, input);
    }
};
} // namespace

int main(int argc, char** argv) {
    if (argc < 2) {
        std::cerr << "Expected the full matrix directory and optional small trace files\n";
        return 1;
    }
    audit test;
    bench::options cfg;
    cfg.ops = 262144;
    for (unsigned hot : {0U, 90U, 100U}) {
        cfg.hit = hot;
        cfg.width = hot ? 8192 : 0;
        test.check(cfg);
    }
    cfg.hit = cfg.width = 0;
    test.check<u64, u128>(cfg);
    test.check<u128, u64>(cfg);
    test.check<u128, u128>(cfg);
    cfg.ops = 524288;
    cfg.orders = 1000000;
    test.check(cfg);
    cfg.width = 8192;
    cfg.hit = 90;
    test.check(cfg);

    cfg.width = 0;
    cfg.ops = 65536;
    cfg.workload = "fifo-churn";
    for (auto side : {"bid", "ask"}) {
        cfg.maker = side;
        test.check(cfg);
    }
    cfg.orders = 100000;
    cfg.workload = "sweep";
    for (auto side : {"bid", "ask"}) {
        cfg.maker = side;
        test.check(cfg);
        test.check<u128>(cfg);
    }

    cfg.maker = "";
    cfg.workload = "trace";
    for (auto name : {"fifo", "levels", "ties-2048", "ties-8192", "random"}) {
        const auto path = (std::filesystem::path(argv[1]) / (std::string{name} + ".csv")).string();
        cfg.trace_path = path;
        if (std::string_view{name} == "fifo" || std::string_view{name} == "levels") {
            test.check(cfg);
        } else {
            test.check<u128>(cfg);
        }
    }
    cfg.orders = 64;
    for (int i = 2; i < argc; ++i) {
        cfg.trace_path = argv[i];
        test.check(cfg);
    }
    std::cout << "Checked " << test.runs << " paired replays, " << test.commands << " commands, "
              << test.fills << " trades\n";
}
