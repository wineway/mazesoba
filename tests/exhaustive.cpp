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
test::lean_trace* trace = nullptr;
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

    template <bool Hybrid, tree_kind Tree, id_index_kind IdIndex, bool Tuned>
    static void check_step(std::span<const order> state, const command& cmd) {
        reference::model<book> model(2);
        for (const auto& entry : state) {
            CHECK(model.apply(entry).second.empty());
        }
        using candidate = test::book<Tuned, Price, Quantity, Hybrid, Tree, IdIndex, 0, 0>;
        candidate actual({2, {Hybrid ? 2U : 0U}, Hybrid ? 1U : 0U});
        auto header = actual.metadata();
        header.order_count = static_cast<std::uint32_t>(state.size());
        CHECK(actual.restore(header, state) == snapshot_error::none);

        if constexpr (Hybrid && Tree == tree_kind::bplus && IdIndex == id_index_kind::linear &&
                      !Tuned) {
            if (trace) {
                trace->start(actual);
                trace->restore(header, state, snapshot_error::none, actual);
            }
        }
        const auto [expected, trades] = std::visit([&](auto c) { return model.apply(c); }, cmd);
        std::size_t n = 0;
        Quantity filled = 0;
        const auto result = actual.apply(cmd, [&](const trade& fill) noexcept {
            CHECK(n < trades.size() && trades[n++] == fill);
            filled += fill.amount.value;
        });
        CHECK(result == expected && n == trades.size() && filled == result.filled.value);
        const auto after = actual.capture();
        CHECK(after.orders == model.orders());
        for (unsigned i = 0; i < 3; ++i) {
            const auto pos = std::ranges::find(after.orders, order_id{i}, &order::id);
            const auto found = actual.find({i});
            CHECK((pos == after.orders.end()) == !found.has_value());
            CHECK(!found || *found == *pos);
        }
        if constexpr (Hybrid && Tree == tree_kind::bplus && IdIndex == id_index_kind::linear &&
                      !Tuned) {
            if (trace) {
                trace->command(cmd, result, trades, actual);
            }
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
    static void check_step(std::span<const order> state, const command& cmd) {
        check_step<Hybrid, Tree, id_index_kind::linear, false>(state, cmd);
        check_step<Hybrid, Tree, id_index_kind::linear, true>(state, cmd);
        check_step<Hybrid, Tree, id_index_kind::grouped, false>(state, cmd);
        check_step<Hybrid, Tree, id_index_kind::grouped, true>(state, cmd);
    }
    static void run() {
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
                check_step<true, tree_kind::bplus>(state, cmd);
                check_step<false, tree_kind::bplus>(state, cmd);
                check_step<true, tree_kind::btree>(state, cmd);
                check_step<false, tree_kind::btree>(state, cmd);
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
    if (output) {
        trace = &output;
    }
    using u64 = std::uint64_t;
    domain<u64, u64>::run();
    domain<u64, uint128_t>::run();
    domain<uint128_t, u64>::run();
    domain<uint128_t, uint128_t>::run();
    output.close();
}
