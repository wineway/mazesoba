#include "check.hpp"
#include "lean_trace.hpp"
#include "policies.hpp"
#include "reference.hpp"

#include <array>
#include <span>
#include <vector>

// Enumerate every canonical book in a finite domain, including both
// permutations of any same-price queue. Compare every outgoing transition
// with the reference, and check volume identities independently of it.
namespace {
using namespace mazesoba;
template <class Price, class Quantity>
struct domain {
    using book = book_types<0, 0, Price, Quantity>;
    using order = typename book::limit_order;
    using command = typename book::command;
    using trade = typename book::trade;

    static Quantity volume(std::span<const order> state) {
        Quantity total = 0;
        for (const auto& entry : state) {
            total += entry.amount.value;
        }
        return total;
    }

    template <bool Hybrid, tree_kind Tree, id_index_kind IdIndex, bool Tuned,
              window_mode Window = window_mode::fixed>
    static void check_step(std::span<const order> state, const command& cmd,
                           test::lean_trace* trace = nullptr) {
        reference::model<book> model(2);
        for (const auto& entry : state) {
            CHECK(model.apply(entry).second.empty());
        }
        using candidate = test::book<Tuned, Price, Quantity, Hybrid, Tree, IdIndex, 0, 0,
                                     default_order_storage, Window, tracking_options{1, 1}>;
        constexpr auto start = !Hybrid ? 0U : Window == window_mode::adaptive ? 100U : 2U;
        constexpr auto width = !Hybrid                           ? 0U
                               : Window == window_mode::adaptive ? 8U
                               : Window == window_mode::manual   ? 2U
                                                                 : 1U;
        candidate actual({2, {start}, width});
        auto header = actual.metadata();
        header.order_count = static_cast<std::uint32_t>(state.size());
        CHECK(actual.restore(header, state) == snapshot_error::none);
        if constexpr (Window == window_mode::manual) {
            CHECK(actual.step_toward({1}).reached);
        }

        if (trace) {
            trace->start(actual);
            trace->restore(header, state, snapshot_error::none, actual);
        }
        const auto [expected, trades] = std::visit([&](auto c) { return model.apply(c); }, cmd);
        std::array<trade, 2> observed{};
        std::size_t n = 0;
        Quantity filled = 0;
        const auto result = actual.apply(cmd, [&](const trade& fill) noexcept {
            CHECK(n < observed.size());
            observed[n++] = fill;
            filled += fill.amount.value;
        });
        const auto matches = std::span(observed).first(n);
        if constexpr (Window == window_mode::manual) {
            CHECK(actual.step_toward({2}).reached);
        }
        const auto after = actual.capture();
        const auto orders = model.orders();
        bool same = result == expected && std::ranges::equal(matches, trades) &&
                    after.orders == orders && actual.empty() == orders.empty() &&
                    actual.size() == orders.size();
        for (unsigned i = 0; i < 3; ++i) {
            const auto pos = std::ranges::find(after.orders, order_id{i}, &order::id);
            const auto found = actual.find({i});
            same &= (pos == after.orders.end()) ? !found : found == *pos;
        }
        for (const auto direction : {side::buy, side::sell}) {
            const auto best = std::ranges::find(after.orders, direction, &order::direction);
            const auto price = direction == side::buy ? actual.best_bid() : actual.best_ask();
            same &= (best == after.orders.end()) ? !price : price == best->limit;
        }
        if (!same) {
            test::lean_trace::mismatch(
                actual, state, orders, [&](auto& dump, const auto& view, bool engine) {
                    dump.command(cmd, engine ? result : expected,
                                 engine ? std::span<const trade>(matches) : std::span(trades),
                                 view);
                });
        }
        CHECK(filled == result.filled.value);
        if (trace) {
            trace->command(cmd, result, trades, actual);
        }
        CHECK(!actual.best_bid() || !actual.best_ask() || *actual.best_bid() < *actual.best_ask());
        if (result.code == status::accepted) {
            const auto input = std::get<order>(cmd).amount.value;
            CHECK(input == result.remaining.value + filled);
            CHECK(volume(state) + input == volume(after.orders) + 2 * filled);
        } else if (result.code == status::cancelled) {
            const auto id = std::get<cancel_order>(cmd).id;
            const auto it = std::ranges::find(state, id, &order::id);
            CHECK(it != state.end() && volume(state) == volume(after.orders) + it->amount.value);
        } else {
            CHECK(std::ranges::equal(state, after.orders) && !filled);
        }
    }

    template <bool Hybrid, tree_kind Tree>
    static void check_step(std::span<const order> state, const command& cmd,
                           test::lean_trace* trace = nullptr) {
        check_step<Hybrid, Tree, id_index_kind::linear, false>(state, cmd, trace);
        check_step<Hybrid, Tree, id_index_kind::linear, true>(state, cmd);
        check_step<Hybrid, Tree, id_index_kind::grouped, false>(state, cmd);
        check_step<Hybrid, Tree, id_index_kind::grouped, true>(state, cmd);
    }
    static void run(test::lean_trace* trace) {
        std::vector<order> orders;
        std::vector<command> commands;
        for (unsigned i = 0; i < 3; ++i) {
            commands.emplace_back(cancel_order{{i}});
            for (const auto direction : {side::buy, side::sell}) {
                for (unsigned p = 1; p <= 3; ++p) {
                    for (unsigned q = 1; q <= 2; ++q) {
                        orders.push_back(order{{i}, direction, {p}, {q}});
                        commands.emplace_back(orders.back());
                    }
                }
            }
        }
        unsigned transitions = 0;
        const auto visit = [&](std::span<const order> state) {
            for (const auto& cmd : commands) {
                // All policies check the same edge. Export it once per width pair.
                check_step<true, tree_kind::bplus>(state, cmd, trace);
                check_step<false, tree_kind::bplus>(state, cmd);
                check_step<true, tree_kind::btree>(state, cmd);
                check_step<false, tree_kind::btree>(state, cmd);
                check_step<true, tree_kind::bplus, id_index_kind::linear, false,
                           window_mode::manual>(state, cmd);
                check_step<true, tree_kind::bplus, id_index_kind::grouped, true,
                           window_mode::adaptive>(state, cmd);
                ++transitions;
            }
        };
        visit({});
        for (const auto& a : orders) {
            visit(std::array{a});
            for (const auto& b : orders) {
                if (a.id == b.id) {
                    continue;
                }
                if (a.direction == b.direction
                        ? (a.direction == side::buy ? a.limit >= b.limit : a.limit <= b.limit)
                        : (a.direction == side::buy && a.limit < b.limit)) {
                    visit(std::array{a, b});
                }
            }
        }
        CHECK(transitions == 397U * 39U);
    }
};
} // namespace

int main(int argc, char** argv) {
    test::lean_trace output(argc, argv);
    auto* trace = output ? &output : nullptr;
    using u64 = std::uint64_t;
    domain<u64, u64>::run(trace);
    domain<u64, uint128_t>::run(trace);
    domain<uint128_t, u64>::run(trace);
    domain<uint128_t, uint128_t>::run(trace);
    output.close();
}
