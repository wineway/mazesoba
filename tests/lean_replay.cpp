#include "lean_trace.hpp"
#include "policies.hpp"
#include "reference.hpp"

#include <array>
#include <limits>

namespace {
using namespace mazesoba;
using enum side;
using u64 = std::uint64_t;
using basic = order_book<2, 3>;
using order = basic::limit_order;
using fast = test::book<true, u64, u64, false, tree_kind::btree, id_index_kind::grouped>;

template <class Book>
void restore(test::lean_trace& trace, Book& book, const typename Book::snapshot& saved,
             snapshot_error expected) {
    const auto before = book.capture();
    const auto result = book.restore(saved);
    CHECK(result == expected);
    CHECK(book.capture() == (result == snapshot_error::none ? saved : before));
    trace.restore(saved.header, saved.orders, result, book);
}

template <hash_mode Mode, prefetch_schedule Schedule>
void batch(test::lean_trace& trace, fast& book, reference::model<fast>& model,
           std::span<const fast::command> commands) {
    using event = std::variant<fast::trade, fast::apply_result>;
    const auto before = model.orders();
    std::vector<event> expected;
    for (const auto& cmd : commands) {
        const auto [result, trades] = std::visit([&](auto c) { return model.apply(c); }, cmd);
        expected.insert(expected.end(), trades.begin(), trades.end());
        expected.emplace_back(result);
    }
    std::vector<event> observed;
    observed.reserve(commands.size() * (book.capacity() + 1));
    auto sink = [&](const auto& item) noexcept {
        CHECK(observed.size() < observed.capacity());
        observed.emplace_back(item);
    };
    book.apply_ready<Mode, Schedule>(commands, sink, sink);
    const auto orders = model.orders();
    if (observed != expected || book.capture().orders != orders) {
        test::lean_trace::mismatch(book, before, orders,
                                   [&](auto& dump, const auto& view, bool engine) {
                                       dump.ready(commands, engine ? observed : expected, view);
                                   });
    }
    trace.ready(commands, observed, book);
}

void restart_example(test::lean_trace& trace) {
    const std::array<basic::command, 5> log{order{{1}, buy, {1}, {1}}, order{{1}, buy, {3}, {1}},
                                            order{{1}, buy, {3}, {3}}, cancel_order{{1}},
                                            cancel_order{{1}}};
    basic source({2, {2}, 1});
    reference::model<basic> prefix(2);
    for (auto id : {2U, 0U}) {
        const order maker{{id}, sell, {2}, {id ? 2U : 1U}};
        CHECK(source.apply(maker) == prefix.apply(maker).first);
    }
    for (std::size_t cut = 0; cut <= log.size(); ++cut) {
        const auto saved = source.capture();
        CHECK(saved.orders == prefix.orders());
        const auto suffix = std::span(log).subspan(cut);
        for (std::size_t split = 0; split <= suffix.size(); ++split) {
            fast target({2});
            trace.start(target);
            restore(trace, target, saved, snapshot_error::none);
            reference::model<fast> model(2);
            for (const auto& o : saved.orders) {
                CHECK(model.apply(o).second.empty());
            }
            batch<hash_mode::scalar, prefetch_schedule::block>(trace, target, model,
                                                               suffix.first(split));
            batch<hash_mode::simd, prefetch_schedule::staggered>(trace, target, model,
                                                                 suffix.subspan(split));
            CHECK(target.empty());
        }
        if (cut < log.size()) {
            const auto [result, trades] =
                std::visit([&](auto c) { return prefix.apply(c); }, log[cut]);
            std::size_t i = 0;
            const auto actual = source.apply(log[cut], [&](const auto& t) noexcept {
                CHECK(i < trades.size() && trades[i++] == t);
            });
            CHECK(actual == result && i == trades.size());
        }
    }
}

template <hash_mode Mode, prefetch_schedule Schedule>
void boundaries(test::lean_trace& trace) {
    // Cancel, reuse, partial fill, rejected duplicate and sweep across blocks.
    std::vector<fast::command> log;
    for (unsigned i = 0; i < 4; ++i) {
        log.emplace_back(order{{i}, sell, {10}, {2}});
    }
    log.emplace_back(order{{8}, buy, {10}, {1}});
    log.emplace_back(order{{0}, buy, {10}, {7}});
    log.emplace_back(cancel_order{{9}});
    log.emplace_back(cancel_order{{2}});
    log.emplace_back(order{{2}, sell, {11}, {1}});
    log.emplace_back(order{{8}, buy, {12}, {8}});
    for (unsigned i = 0; i < 7; ++i) {
        log.emplace_back(cancel_order{{i}});
    }
    // Repeat across the staged cutover and multiple rotations of all three buffers.
    const auto cycle = log;
    for (unsigned i = 1; i < 4; ++i) {
        log.insert(log.end(), cycle.begin(), cycle.end());
    }
    for (unsigned n : {0U, 1U, 7U, 8U, 9U, 15U, 16U, 17U, 31U, 32U, 33U, 64U, 65U}) {
        fast book({8});
        trace.start(book);
        reference::model<fast> model(8);
        batch<Mode, Schedule>(trace, book, model, std::span(log).first(n));
        batch<Mode, Schedule>(trace, book, model, std::span(log).subspan(n));
    }
}

void malformed_snapshots(test::lean_trace& trace) {
    using enum snapshot_error;
    basic source({64});
    for (unsigned i = 0; i < 40; ++i) {
        CHECK(source.apply(order{{i}, buy, {10}, {1}}).code == status::accepted);
    }
    CHECK(source.apply(order{{40}, sell, {12}, {1}}).code == status::accepted);
    CHECK(source.apply(order{{41}, sell, {14}, {1}}).code == status::accepted);
    const auto saved = source.capture();
    fast target({64});
    trace.start(target);
    auto reject = [&](snapshot_error expected, auto change) {
        auto bad = saved;
        change(bad);
        restore(trace, target, bad, expected);
    };
    reject(incompatible, [](auto& s) {
        ++s.header.version;
        s.orders.clear();
    });
    reject(incompatible, [](auto& s) { ++s.header.price_precision; });
    reject(incompatible, [](auto& s) { ++s.header.quantity_precision; });
    reject(incompatible, [](auto& s) { s.header.price_bits = 128; });
    reject(incompatible, [](auto& s) { s.header.quantity_bits = 128; });
    reject(incompatible, [](auto& s) { ++s.header.max_orders; });
    reject(invalid_count, [](auto& s) { s.orders.pop_back(); });
    reject(invalid_count, [](auto& s) {
        s.header.order_count = 65;
        s.orders.resize(65);
    });
    reject(invalid_order, [](auto& s) { s.orders.back().amount = {}; });
    reject(invalid_order, [](auto& s) { s.orders.back().limit = {}; });
    reject(invalid_order, [](auto& s) { s.orders.back().direction = static_cast<side>(255); });
    reject(invalid_ordering, [](auto& s) { s.orders.back() = s.orders.front(); });
    reject(invalid_ordering, [](auto& s) { s.orders.back().limit = {10}; });
    reject(crossed_book, [](auto& s) {
        s.orders[40].limit = {10};
        s.orders[40].id = {1};
    });
    reject(duplicate_id, [](auto& s) { s.orders.back().id = {1}; });
    restore(trace, target, saved, none);
    reject(not_empty, [](auto& s) { ++s.header.version; });
}

template <class P, class Q>
void extremes(test::lean_trace& trace) {
    using book =
        order_book<std::numeric_limits<P>::digits10, std::numeric_limits<Q>::digits10, P, Q>;
    using limit = typename book::limit_order;
    constexpr auto p = std::numeric_limits<P>::max();
    constexpr auto q = std::numeric_limits<Q>::max();
    constexpr auto id = std::numeric_limits<u64>::max();
    book actual({1, {p}, 1});
    reference::model<book> model(1);
    trace.start(actual);
    auto apply = [&](typename book::command cmd) {
        const auto before = model.orders();
        const auto [want, trades] = std::visit([&](auto c) { return model.apply(c); }, cmd);
        std::vector<typename book::trade> observed;
        observed.reserve(1);
        const auto result = actual.apply(cmd, [&](const auto& t) noexcept {
            CHECK(observed.empty());
            observed.push_back(t);
        });
        const auto orders = model.orders();
        if (result != want || observed != trades || actual.capture().orders != orders) {
            test::lean_trace::mismatch(
                actual, before, orders, [&](auto& dump, const auto& view, bool engine) {
                    dump.command(cmd, engine ? result : want, engine ? observed : trades, view);
                });
        }
        trace.command(cmd, result, observed, actual);
    };
    apply(limit{{id}, sell, {p}, {q}});
    apply(limit{{id}, static_cast<side>(255), {}, {}});
    apply(limit{{id}, buy, {}, {}});
    apply(limit{{id}, buy, {p}, {}});
    apply(limit{{id}, buy, {p}, {q}});
    apply(limit{{0}, buy, {p - 1}, {q}});
    apply(limit{{0}, buy, {p}, {q - 1}});
    apply(limit{{0}, buy, {p}, {q}});
    apply(cancel_order{{0}});
    apply(cancel_order{{id}});
    if constexpr (sizeof(P) == 16) {
        for (P x : {P{1} << 64, (P{1} << 64) - 1, (P{1} << 64) + 1}) {
            apply(limit{{id}, sell, {x}, {1}});
            apply(limit{{0}, buy, {x}, {1}});
        }
    }
    if constexpr (sizeof(Q) == 16) {
        for (Q x : {Q{1} << 64, (Q{1} << 64) - 1, (Q{1} << 64) + 1}) {
            apply(limit{{id}, buy, {1}, {x}});
            apply(limit{{0}, sell, {1}, {x}});
        }
    }
}
} // namespace

int main(int argc, char** argv) {
    test::lean_trace trace(argc, argv);
    CHECK(trace);
    restart_example(trace);
    malformed_snapshots(trace);
    boundaries<hash_mode::scalar, prefetch_schedule::block>(trace);
    boundaries<hash_mode::scalar, prefetch_schedule::staggered>(trace);
    boundaries<hash_mode::simd, prefetch_schedule::block>(trace);
    boundaries<hash_mode::simd, prefetch_schedule::staggered>(trace);
    boundaries<hash_mode::scalar, prefetch_schedule::two_stage>(trace);
    boundaries<hash_mode::simd, prefetch_schedule::two_stage>(trace);
    boundaries<hash_mode::scalar, prefetch_schedule::three_stage>(trace);
    boundaries<hash_mode::simd, prefetch_schedule::three_stage>(trace);
    extremes<u64, u64>(trace);
    extremes<u64, uint128_t>(trace);
    extremes<uint128_t, u64>(trace);
    extremes<uint128_t, uint128_t>(trace);
    trace.close();
}
