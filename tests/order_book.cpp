#include "check.hpp"
#include <mazesoba/order_book.hpp>

#include <array>
#include <cstdint>
#include <limits>
#include <stdexcept>
#include <type_traits>
#include <vector>

using namespace mazesoba;
using enum mazesoba::side;
using enum mazesoba::status;
using u64 = std::uint64_t;
using u128 = uint128_t;

template <unsigned P, unsigned Q, class A, class B>
concept valid_book = requires { typename order_book<P, Q, A, B>; };
static_assert(valid_book<19, 38, u64, u128>);
static_assert(!valid_book<20, 0, u64, u128>);
static_assert(!valid_book<0, 39, u64, u128>);
static_assert(!valid_book<0, 0, std::uint32_t, u64>);
static_assert(!valid_book<0, 0, std::int64_t, u64>);
template <tree_kind Kind>
concept valid_tree = requires { typename order_book<2, 3, u64, u64, false, Kind>; };
static_assert(!valid_tree<static_cast<tree_kind>(255)>);
template <id_index_kind Kind>
concept valid_ids = requires { typename order_book<2, 3, u64, u64, true, tree_kind::bplus, Kind>; };
static_assert(!valid_ids<static_cast<id_index_kind>(255)>);
template <id_index_kind Ids, maker_lookup Maker>
concept valid_maker = requires {
    typename order_book<2, 3, u64, u64, false, tree_kind::btree, Ids, tree_options{}, Maker>;
};
static_assert(!valid_maker<id_index_kind::linear, maker_lookup::bucket>);
static_assert(!valid_maker<id_index_kind::linear, maker_lookup::home_lane>);
static_assert(!valid_maker<id_index_kind::grouped, static_cast<maker_lookup>(255)>);
using default_book = order_book<2, 3>;
using pure_book = order_book<2, 3, u64, u64, false>;
using grouped_book = order_book<2, 3, u64, u64, true, tree_kind::bplus, id_index_kind::grouped>;
static_assert(default_book::id_policy == id_index_kind::linear);
static_assert(default_book::storage_policy == order_storage::shared_blocks);
static_assert(pure_book::storage_policy == order_storage::shared_blocks);
static_assert(grouped_book::id_policy == id_index_kind::grouped);
static_assert(std::same_as<grouped_book::command, default_book::command>);
static_assert(std::same_as<grouped_book::snapshot, default_book::snapshot>);
static_assert(default_book::use_hybrid && default_book::sparse_tree == tree_kind::bplus);
static_assert(!pure_book::use_hybrid && sizeof(pure_book) < sizeof(default_book));
static_assert(std::same_as<pure_book::command, default_book::command>);
static_assert(std::same_as<pure_book::snapshot, default_book::snapshot>);
static_assert(!std::convertible_to<default_book::price, default_book::quantity>);
static_assert(!std::convertible_to<default_book::price, order_book<3, 3>::price>);
static_assert(!std::convertible_to<order_id, default_book::quantity>);
static_assert(sizeof(default_book::price) == sizeof(u64));
static_assert(sizeof(order_book<0, 18, u64, u128>::quantity) == sizeof(u128));
static_assert(std::is_trivially_copyable_v<default_book::command>);
static_assert(noexcept(std::declval<default_book&>().apply(cancel_order{})));
static_assert(noexcept(
    std::declval<const default_book&>().prefetch(std::declval<const default_book::command&>())));

template <class Book>
void prefetch_hints() {
    using order = typename Book::limit_order;
    Book book({2});
    const order first{{0}, buy, {10}, {2}};
    const order reused{{0}, sell, {15}, {7}};
    const cancel_order cancel{{0}};
    const typename Book::command later{cancel};
    const auto& view = book;
    view.prefetch(cancel);
    view.prefetch(first);
    CHECK(book.empty());
    CHECK(book.apply(first).code == accepted);
    const auto before = book.capture();
    view.prefetch(order_id{std::numeric_limits<u64>::max()});
    view.prefetch(reused);
    view.prefetch(later);
    CHECK(book.capture() == before);
    CHECK(book.apply(cancel).code == cancelled);
    CHECK(book.apply(reused).code == accepted);
    CHECK(book.find({0}) == reused);
    CHECK(book.apply(later).code == cancelled);
    CHECK(book.empty());
}

template <class Fn>
void throws_config(Fn fn) {
    try {
        fn();
        CHECK(false);
    } catch (const std::invalid_argument&) {
    }
}

template <tree_kind Kind>
void pure_index() {
    using pure = order_book<2, 3, u64, u64, false, Kind>;
    static_assert(pure::sparse_tree == Kind && !pure::use_hybrid);
    throws_config([] { pure invalid({4, {1}, 0}); });
    throws_config([] { pure invalid({4, {}, 1}); });
    default_book source({4, {99}, 3});
    for (u64 i = 1; i <= 4; ++i) {
        CHECK(source.apply(default_book::limit_order{{i}, buy, {97 + i}, {i}}).code == accepted);
    }
    pure restored({4});
    CHECK(restored.memory().dense_index == 0);
    auto malformed = source.capture();
    malformed.orders.back().id = malformed.orders.front().id;
    CHECK(restored.restore(malformed) == snapshot_error::duplicate_id);
    CHECK(restored.empty() && !restored.best_bid());
    CHECK(restored.restore(source.capture()) == snapshot_error::none);
    CHECK(restored.capture() == source.capture());
    const default_book::limit_order sweep{{0}, sell, {98}, {11}};
    CHECK(restored.apply(sweep) == source.apply(sweep));
    CHECK(restored.capture() == source.capture());
}

template <class Book>
void config_tests() {
    using P = typename Book::price_rep;
    constexpr P max = std::numeric_limits<P>::max();
    constexpr auto huge = std::size_t{1} << 32;
    throws_config([=] { Book invalid({0}); });
    throws_config([=] { Book invalid({huge}); });
    throws_config([=] { Book invalid({4, {}, huge}); });
    throws_config([=] { Book invalid({4, {max}, 2}); });
    throws_config([=] { Book invalid({4}, nullptr); });
    Book valid({1, {max}, 1});
    CHECK(valid.empty() && valid.capacity() == 1);
    CHECK(!valid.best_bid() && !valid.best_ask());
}

template <class Book>
void matching() {
    using order = typename Book::limit_order;
    using result = typename Book::apply_result;
    using trade = typename Book::trade;
    Book book({8, {100}, 2});
    std::array<trade, 16> fills{};
    std::size_t used = 0;
    auto sink = [&](const trade& fill) noexcept {
        CHECK(used < fills.size());
        fills[used++] = fill;
    };
    auto apply = [&](order ord) {
        return book.apply(ord, sink);
    };
    CHECK(apply({{1}, sell, {101}, {20}}) == result{accepted, {}, {20}});
    CHECK(apply({{2}, sell, {99}, {10}}).code == accepted);
    CHECK(apply({{3}, sell, {101}, {15}}).code == accepted);
    CHECK(apply({{4}, sell, {102}, {30}}).code == accepted);
    CHECK(apply({{5}, sell, {100}, {7}}).code == accepted);
    CHECK(book.best_ask()->value == 99 && !book.best_bid());
    CHECK(used == 0);

    CHECK(apply({{6}, buy, {101}, {25}}) == result{accepted, {25}, {}});
    CHECK(used == 3);
    CHECK(fills[0] == trade{{2}, {6}, {99}, {10}});
    CHECK(fills[1] == trade{{5}, {6}, {100}, {7}});
    CHECK(fills[2] == trade{{1}, {6}, {101}, {8}});
    CHECK(book.find({1}) == order{{1}, sell, {101}, {12}});
    CHECK(book.size() == 3 && !book.find({2}));
    CHECK(apply({{7}, buy, {102}, {60}}) == result{accepted, {57}, {3}});
    CHECK(used == 6);
    CHECK(fills[3] == trade{{1}, {7}, {101}, {12}});
    CHECK(fills[4] == trade{{3}, {7}, {101}, {15}});
    CHECK(fills[5] == trade{{4}, {7}, {102}, {30}});
    CHECK(!book.best_ask() && book.best_bid()->value == 102);

    CHECK(apply({{1}, buy, {100}, {11}}).code == accepted);
    CHECK(apply({{2}, buy, {99}, {1}}).code == accepted);
    CHECK(apply({{3}, sell, {100}, {100}}) == result{accepted, {14}, {86}});
    CHECK(fills[6] == trade{{7}, {3}, {102}, {3}});
    CHECK(fills[7] == trade{{1}, {3}, {100}, {11}});
    CHECK(book.best_ask()->value == 100 && book.best_bid()->value == 99);
    CHECK(apply({{4}, sell, {99}, {1}}) == result{accepted, {1}, {}});
    CHECK(fills[8] == trade{{2}, {4}, {99}, {1}});
    CHECK(book.size() == 1 && !book.best_bid());
    CHECK(book.apply(cancel_order{{3}}, sink).code == cancelled);
    CHECK(book.empty() && used == 9);

    for (u64 id = 0; id < 5; ++id) {
        CHECK(apply({{id}, buy, {10}, {1}}).code == accepted);
    }
    for (auto id : {2U, 4U, 0U}) {
        CHECK(book.apply(cancel_order{{id}}).code == cancelled);
        CHECK(!book.find({id}));
    }
    CHECK(apply({{0}, buy, {10}, {1}}).code == accepted);
    CHECK(apply({{6}, sell, {10}, {3}}).code == accepted);
    CHECK(fills[9].maker.value == 1 && fills[10].maker.value == 3 && fills[11].maker.value == 0);
    CHECK(book.empty() && used == 12);
}

template <class Book>
void rejection_and_capacity() {
    using order = typename Book::limit_order;
    using result = typename Book::apply_result;
    Book book({1, {100}, 1});
    CHECK(book.apply(order{{0}, buy, {100}, {5}}).code == accepted);
    const auto original = book.capture();
    auto reject = [&](order ord, status expected) {
        CHECK(book.apply(ord, [](const auto&) noexcept { CHECK(false); }) == result{expected});
        CHECK(original == book.capture());
    };
    reject({{0}, static_cast<side>(100), {0}, {0}}, invalid_side);
    reject({{0}, sell, {0}, {0}}, invalid_price);
    reject({{0}, sell, {100}, {0}}, invalid_quantity);
    reject({{0}, sell, {100}, {10}}, duplicate_id);
    reject({{1}, buy, {101}, {1}}, capacity_exceeded);
    reject({{1}, sell, {101}, {1}}, capacity_exceeded);
    CHECK(book.apply(cancel_order{{1}}).code == unknown_id);
    CHECK(original == book.capture());
    CHECK(book.apply(order{{1}, sell, {99}, {1}}) == result{accepted, {1}, {}});
    CHECK(book.find({0})->amount.value == 4);
    CHECK(book.apply(order{{1}, sell, {99}, {8}}) == result{accepted, {4}, {4}});
    CHECK(book.find({1}) == order{{1}, sell, {99}, {4}});
    CHECK(book.size() == 1 && !book.find({0}));
    CHECK(book.apply(order{{0}, buy, {100}, {4}}) == result{accepted, {4}, {}});
    CHECK(book.empty());
}

template <class Book>
void extremes() {
    using P = typename Book::price_rep;
    using Q = typename Book::quantity_rep;
    using order = typename Book::limit_order;
    using result = typename Book::apply_result;
    constexpr P max_p = std::numeric_limits<P>::max();
    constexpr Q max_q = std::numeric_limits<Q>::max();
    constexpr order_id max_id{std::numeric_limits<u64>::max()};
    Book book({4, {max_p - 1}, 2});
    CHECK(book.apply(order{max_id, sell, {max_p}, {max_q}}).code == accepted);
    CHECK(book.apply(order{{1}, sell, {max_p}, {max_q}}).code == accepted);
    CHECK(book.apply(order{{0}, buy, {max_p - 1}, {max_q}}).code == accepted);
    CHECK(book.apply(order{{2}, buy, {max_p}, {max_q - 1}}) == result{accepted, {max_q - 1}, {}});
    CHECK(book.find(max_id)->amount.value == 1);
    CHECK(book.apply(order{{3}, buy, {max_p}, {max_q}}) == result{accepted, {max_q}, {}});
    CHECK(!book.find(max_id) && book.find({1})->amount.value == 1);
    CHECK(book.apply(order{max_id, sell, {1}, {max_q}}) == result{accepted, {max_q}, {}});
    CHECK(!book.best_bid());
    CHECK(book.best_ask()->value == max_p);
    if constexpr (sizeof(P) > 8) {
        constexpr P far = max_p - (P{1} << 64);
        CHECK(book.apply(order{{4}, sell, {far}, {max_q}}).code == accepted);
        CHECK(book.best_ask()->value == far);
        CHECK(book.apply(order{{5}, buy, {far}, {max_q}}).filled.value == max_q);
        CHECK(book.best_ask()->value == max_p);
    }
}

template <class Book>
void snapshots() {
    using order = typename Book::limit_order;
    Book origin({8, {99}, 3});
    Book restored({8});
    Book hybrid({8, {99}, 3});
    for (order ord :
         {order{{1}, buy, {98}, {2}}, order{{2}, buy, {99}, {3}}, order{{3}, buy, {99}, {4}},
          order{{4}, sell, {102}, {5}}, order{{5}, sell, {101}, {6}}}) {
        CHECK(origin.apply(ord).code == accepted);
    }
    auto state = origin.capture();
    CHECK(state.orders[0].id.value == 2 && state.orders[1].id.value == 3);
    CHECK(state.orders[2].id.value == 1 && state.orders[3].id.value == 5);
    using enum snapshot_error;
    auto reject = [&](auto change, snapshot_error expected) {
        auto copy = state;
        change(copy);
        for (auto* target : {&restored, &hybrid}) {
            CHECK(target->restore(copy) == expected);
            CHECK(target->empty() && !target->best_bid() && !target->best_ask());
            CHECK(target->capture().orders.empty());
            CHECK(!target->find({1}));
        }
    };
    reject([](auto& s) { ++s.header.version; }, incompatible);
    reject([](auto& s) { ++s.header.price_precision; }, incompatible);
    reject([](auto& s) { ++s.header.quantity_precision; }, incompatible);
    reject([](auto& s) { ++s.header.price_bits; }, incompatible);
    reject([](auto& s) { ++s.header.quantity_bits; }, incompatible);
    reject([](auto& s) { ++s.header.max_orders; }, incompatible);
    reject([](auto& s) { s.orders.pop_back(); }, invalid_count);
    reject(
        [](auto& s) {
            s.header.order_count = 9;
            s.orders.resize(9);
        },
        invalid_count);
    reject([](auto& s) { s.orders.back().amount.value = 0; }, invalid_order);
    reject([](auto& s) { s.orders.back().limit.value = 0; }, invalid_order);
    reject([](auto& s) { s.orders.back().direction = static_cast<side>(9); }, invalid_order);
    reject([](auto& s) { s.orders[2].id = s.orders[0].id; }, snapshot_error::duplicate_id);
    reject([](auto& s) { std::swap(s.orders[0], s.orders[2]); }, invalid_ordering);
    reject([](auto& s) { std::swap(s.orders[3], s.orders[4]); }, invalid_ordering);
    reject([](auto& s) { s.orders[4].direction = buy; }, invalid_ordering);
    reject([](auto& s) { s.orders[3].limit = {99}; }, crossed_book);
    CHECK(hybrid.restore(state) == none);
    CHECK(hybrid.capture() == state);
    CHECK(restored.restore(state) == none);
    CHECK(restored.capture() == state);
    CHECK(restored.restore(state) == not_empty);
    CHECK(restored.capture() == state);
    CHECK(origin.apply(order{{6}, sell, {99}, {4}}) == restored.apply(order{{6}, sell, {99}, {4}}));
    CHECK(origin.capture() == restored.capture());
    CHECK(restored.find({3})->amount.value == 3);
}

template <class Book>
void suite() {
    prefetch_hints<Book>();
    config_tests<Book>();
    matching<Book>();
    rejection_and_capacity<Book>();
    extremes<Book>();
    snapshots<Book>();
}

template <maker_lookup Maker, class Quantity = u64>
void displaced_residual() {
    using candidate = order_book<2, 3, u64, Quantity, true, tree_kind::bplus,
                                 id_index_kind::grouped, tree_options{}, Maker>;
    candidate book({48});
    static_assert(candidate::order_node_bytes == sizeof(Quantity) + 24);
    CHECK(book.order_slots() == 120);
    // All IDs probe the last of eight groups first. The taker reserves a
    // lane three groups away, then empties every group it probed through.
    std::array<order_id, 37> keys{};
    std::uint64_t next = 0;
    for (auto& id : keys) {
        while ((detail::mix_id({next}) & 7) != 7) {
            ++next;
        }
        id = {next++};
    }
    using order = typename candidate::limit_order;
    for (unsigned i = 0; i < 36; ++i) {
        CHECK(book.apply(order{keys[i], sell, {100}, {1}}).remaining.value == 1);
    }
    const auto state = book.capture();
    const order sweep{keys.back(), buy, {100}, {37}};
    CHECK(book.apply(sweep).remaining.value == 1);
    CHECK(book.find(sweep.id) == order{sweep.id, buy, {100}, {1}});
    CHECK(book.apply(sweep).code == duplicate_id);
    CHECK(book.apply(cancel_order{sweep.id}).code == cancelled);
    CHECK(book.empty());

    // Roll back a duplicate well beyond a full group and reuse all storage.
    auto bad = state;
    bad.orders.back().id = state.orders[24].id;
    CHECK(book.restore(bad) == snapshot_error::duplicate_id);
    CHECK(book.empty() && book.restore(state) == snapshot_error::none);
    CHECK(book.capture() == state);
    CHECK(book.apply(sweep).remaining.value == 1);
    // Fill the displaced residual after reusing a previously occupied slot.
    CHECK(book.apply(order{keys[0], sell, {100}, {1}}).filled.value == 1);
    CHECK(book.empty() && book.restore(state) == snapshot_error::none);
}

int main() {
    displaced_residual<maker_lookup::by_id>();
    displaced_residual<maker_lookup::by_slot>();
    displaced_residual<maker_lookup::home_lane>();
    displaced_residual<maker_lookup::bucket>();
    displaced_residual<maker_lookup::home_lane, u128>();
    displaced_residual<maker_lookup::bucket, u128>();
    pure_index<tree_kind::bplus>();
    pure_index<tree_kind::btree>();
    suite<order_book<2, 3>>();
    suite<order_book<2, 18, u64, u128>>();
    suite<order_book<18, 3, u128, u64>>();
    suite<order_book<38, 38, u128, u128>>();
    suite<grouped_book>();
    suite<order_book<38, 38, u128, u128, true, tree_kind::btree, id_index_kind::grouped>>();
}
