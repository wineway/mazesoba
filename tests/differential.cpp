#include "check.hpp"
#include "lean_trace.hpp"
#include "policies.hpp"
#include "reference.hpp"

#include <cstdio>
#include <random>
#include <vector>

using namespace mazesoba;
using u64 = std::uint64_t;
using u128 = uint128_t;

template <class Book>
bool same_book(const Book& book, const std::vector<typename Book::limit_order>& expected,
               bool check_all_ids) {
    using price = typename Book::price;
    std::optional<price> bid, ask;
    bool same = book.size() == expected.size() && book.empty() == expected.empty();
    std::size_t offset = 0;
    book.visit_orders([&](const auto& order) {
        if (offset >= expected.size() || order != expected[offset++] ||
            (check_all_ids && book.find(order.id) != order)) {
            same = false;
        }
        if (order.direction == side::buy && !bid) {
            bid = order.limit;
        } else if (order.direction == side::sell && !ask) {
            ask = order.limit;
        }
    });
    return same && offset == expected.size() && bid == book.best_bid() && ask == book.best_ask() &&
           (!bid || !ask || *bid < *ask);
}

template <class P, class Q, id_index_kind IdIndex, bool Tuned>
void run(u64 seed, unsigned capacity, unsigned steps, bool wide, test::lean_trace* trace) {
    using Book = test::book<Tuned, P, Q, true, tree_kind::bplus, IdIndex>;
    using order = typename Book::limit_order;
    using command = typename Book::command;
    using trade = typename Book::trade;
    std::mt19937_64 rng(seed);
    const P center = wide ? std::numeric_limits<P>::max() / 2 : 1000;
    const P start = center - 64;
    Book hybrid({capacity, {start}, 129});
    test::book<Tuned, P, Q, false, tree_kind::bplus, IdIndex> tree({capacity});
    test::book<Tuned, P, Q, true, tree_kind::btree, IdIndex> hybrid_btree({capacity, {start}, 129});
    test::book<Tuned, P, Q, false, tree_kind::btree, IdIndex> pure_btree({capacity});
    constexpr auto storage = Tuned ? order_storage::exclusive_blocks : order_storage::flat;
    test::book<Tuned, P, Q, true, tree_kind::bplus, IdIndex, 2, 3, storage> alternative(
        {capacity, {start}, 129});
    constexpr auto other =
        IdIndex == id_index_kind::linear ? id_index_kind::grouped : id_index_kind::linear;
    test::book<!Tuned, P, Q, true, tree_kind::bplus, other> replay({capacity, {center}, 1});
    reference::model<Book> model(capacity);
    const auto checkpoint = steps / 4 + rng() % (steps / 2);
    std::vector<order> previous;
    std::vector<trade> actual;
    actual.reserve(capacity);
    std::fprintf(stderr, "seed=%llu capacity=%u steps=%u wide=%d tuned=%d checkpoint=%llu\n",
                 static_cast<unsigned long long>(seed), capacity, steps, wide, Tuned,
                 static_cast<unsigned long long>(checkpoint));

    if (trace) {
        trace->start(hybrid);
    }
    for (unsigned step = 0; step < steps; ++step) {
        if (step == checkpoint) {
            CHECK(replay.restore(pure_btree.capture()) == snapshot_error::none);
            CHECK(replay.capture() == tree.capture());
            if (trace) {
                const auto saved = pure_btree.capture();
                trace->start(replay);
                trace->restore(saved.header, saved.orders, snapshot_error::none, replay);
            }
        }
        // Alternate passive accumulation, random crosses and cancellation
        // bursts. Reusing the small ID domain creates duplicates and misses.
        const auto phase = (step / 300) % 4;
        const auto pick = rng() % 100;
        order_id id{rng() % (capacity * 2U)};
        if (step % 503 == 0) {
            id.value = std::numeric_limits<u64>::max();
        }
        command cmd = cancel_order{id};
        if (pick >= (phase == 2 ? 70U : 16U)) {
            auto direction = rng() % 2 == 0 ? side::buy : side::sell;
            P limit = center + (rng() % 321) - 160;
            if (phase == 0 || phase == 3) {
                limit = direction == side::buy ? center - 1 - rng() % 160 : center + rng() % 160;
            }
            Q amount = 1 + rng() % 50;
            switch (rng() % 131) {
            case 0:
                limit = 0;
                break;
            case 1:
                amount = 0;
                break;
            case 2:
                direction = static_cast<side>(7);
                break;
            case 3:
                limit = std::numeric_limits<P>::max();
                break;
            case 4:
                limit = 1;
                break;
            case 5:
                amount = std::numeric_limits<Q>::max();
                break;
            case 6:
                amount = std::numeric_limits<Q>::max() - 1;
                break;
            default:
                break;
            }
            cmd = order{id, direction, {limit}, {amount}};
        }

        auto [expected, fills] = std::visit([&](auto ord) { return model.apply(ord); }, cmd);
        auto state = model.orders();
        const auto verify = [&](auto& book) {
            actual.clear();
            const auto result = book.apply(cmd, [&](const trade& fill) noexcept {
                CHECK(actual.size() < capacity && fill.amount.value > 0);
                actual.push_back(fill);
            });
            const auto pos = std::ranges::find(state, id, &order::id);
            const auto found = book.find(id);
            const bool lookup = (pos == state.end()) ? !found : found == *pos;
            if (result != expected || actual != fills || !lookup ||
                !same_book(book, state, step % 113 == 0)) {
                std::fprintf(stderr, "differential failure at step %u\n", step);
                test::lean_trace::mismatch(book, previous, state,
                                           [&](auto& dump, const auto& view, bool engine) {
                                               dump.command(cmd, engine ? result : expected,
                                                            engine ? actual : fills, view);
                                           });
            }
        };
        verify(hybrid);
        verify(tree);
        verify(hybrid_btree);
        verify(pure_btree);
        verify(alternative);
        if (trace) {
            trace->command(cmd, expected, fills, hybrid);
        }
        if (step >= checkpoint) {
            replay.prefetch(cmd);
            verify(replay);
        }
        previous = std::move(state);
    }
    CHECK(hybrid.capture() == tree.capture() && hybrid.capture() == replay.capture());
}

template <class P, class Q, id_index_kind IdIndex, bool Tuned>
void suite(test::lean_trace* trace = nullptr) {
    run<P, Q, IdIndex, Tuned>(0xc001, 1, 2000, false, trace);
    run<P, Q, IdIndex, Tuned>(0xc002, 13, 5000, true, trace);
    run<P, Q, IdIndex, Tuned>(0xc003, 128, 15000, false, trace);
    run<P, Q, IdIndex, Tuned>(0xc004, 257, 10000, true, trace);
}

template <class P, class Q>
void suite(test::lean_trace* trace) {
    suite<P, Q, id_index_kind::linear, false>(trace);
    suite<P, Q, id_index_kind::linear, true>();
    suite<P, Q, id_index_kind::grouped, false>();
    suite<P, Q, id_index_kind::grouped, true>();
}

int main(int argc, char** argv) {
    test::lean_trace output(argc, argv);
    auto* trace = output ? &output : nullptr;
    suite<u64, u64>(trace);
    suite<u64, u128>(trace);
    suite<u128, u64>(trace);
    suite<u128, u128>(trace);
    output.close();
}
