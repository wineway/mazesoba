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
static_assert(std::same_as<order_book_with<2, 3>, default_book>);
static_assert(std::same_as<order_book_with<2, 3, {.hybrid = false}>, pure_book>);
static_assert(std::same_as<order_book_with<2, 3, {.ids = id_index_kind::grouped}>, grouped_book>);

constexpr book_options tuned{.tree = tree_kind::btree,
                             .ids = id_index_kind::grouped,
                             .nodes = {.simd_search = true, .split_prices = true},
                             .maker = maker_lookup::bucket,
                             .storage = order_storage::shared_blocks,
                             .window = window_mode::adaptive,
                             .tracking = {.sample_interval = 32, .confirmations = 2}};
using positional =
    order_book<18, 3, u128, u64, true, tree_kind::btree, id_index_kind::grouped,
               tree_options{.simd_search = true, .split_prices = true}, maker_lookup::bucket,
               order_storage::shared_blocks, window_mode::adaptive, tracking_options{32, 2}>;
static_assert(std::same_as<order_book_with<18, 3, tuned, u128>, positional>);
static_assert(std::same_as<order_book_with<2, 38, {}, u64, u128>, order_book<2, 38, u64, u128>>);

template <book_options Options>
concept valid_options = requires { typename order_book_with<2, 3, Options>; };
static_assert(valid_options<tuned>);
static_assert(!valid_options<book_options{.hybrid = false, .window = window_mode::manual}>);
static_assert(!valid_options<book_options{.maker = maker_lookup::bucket}>);
static_assert(!valid_options<book_options{.storage = static_cast<order_storage>(255)}>);
static_assert(!valid_options<book_options{.window = window_mode::adaptive,
                                          .tracking = {.sample_interval = 0}}>);

static_assert(default_book::id_policy == id_index_kind::linear);
static_assert(default_book::storage_policy == order_storage::flat);
static_assert(pure_book::storage_policy == order_storage::flat);
static_assert(grouped_book::storage_policy == order_storage::flat);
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
    CHECK(book.order_slots() == 48);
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

template <window_mode Window, class Key = u64, tracking_options Options = tracking_options{}>
using sliding_book = order_book_with<2, 3, {.window = Window, .tracking = Options}, Key>;

template <class T>
concept manual_api = requires(T& book) { book.step_toward(typename T::price{}); };
template <bool Hybrid, window_mode Mode, tracking_options Options = tracking_options{}>
concept valid_window = requires {
    typename order_book<2, 3, u64, u64, Hybrid, tree_kind::bplus, id_index_kind::linear,
                        tree_options{}, maker_lookup::by_id, default_order_storage, Mode, Options>;
};
static_assert(!valid_window<false, window_mode::manual>);
static_assert(!valid_window<false, window_mode::adaptive>);
static_assert(!valid_window<true, window_mode::adaptive, tracking_options{0, 1}>);
static_assert(!valid_window<true, window_mode::adaptive, tracking_options{1, 0}>);
static_assert(default_book::window_policy == window_mode::fixed);
static_assert(!manual_api<pure_book> && !manual_api<default_book>);
static_assert(manual_api<sliding_book<window_mode::manual>>);
static_assert(!manual_api<sliding_book<window_mode::adaptive>>);
static_assert(std::same_as<sliding_book<window_mode::manual>::snapshot, default_book::snapshot>);

void manual_window() {
    using book = sliding_book<window_mode::manual>;
    using order = book::limit_order;
    using step = book::window_step;
    book empty_range({9, {100}, 0});
    CHECK(empty_range.step_toward({101}) == step{{100}, false});
    CHECK(empty_range.step_toward({100}) == step{{100}, true});

    book actual({9, {100}, 8});
    for (u64 p : {100U, 101U, 102U, 106U, 107U, 108U, 109U}) {
        CHECK(actual.apply(order{{p}, p <= 102 ? buy : sell, {p}, {1}}).code == accepted);
    }
    const auto source = actual.capture();
    CHECK(actual.step_toward({102}) == step{{101}, false, 1, 1});
    CHECK(actual.step_toward({102}) == step{{102}, true, 1, 1});
    CHECK(actual.step_toward({~u64{}}) == step{{102}, false, 0, 0, window_error::invalid_target});
    CHECK(actual.window_start().value == 102 && actual.window_width() == 8);
    CHECK(actual.capture() == source);
    CHECK(actual.best_bid()->value == 102 && actual.best_ask()->value == 106);
    CHECK(actual.step_toward({50}) == step{{101}, false, 1, 1});
    CHECK(actual.step_toward({500}) == step{{102}, false, 1, 1});
    CHECK(actual.restore(source) == snapshot_error::not_empty);
    CHECK(actual.window_start().value == 102 && actual.capture() == source);
    pure_book pure({9});
    CHECK(pure.restore(actual.capture()) == snapshot_error::none);
    book dest({9, {100}, 8});
    CHECK(dest.step_toward({102}).reached);
    auto invalid = source;
    invalid.orders.back().id = invalid.orders.front().id;
    CHECK(dest.restore(invalid) == snapshot_error::duplicate_id);
    CHECK(dest.empty() && dest.window_start().value == 102);
    CHECK(dest.restore(pure.capture()) == snapshot_error::none);
    CHECK(dest.capture() == source && dest.window_start().value == 102);
    u64 next = 106;
    const order sweep{{500}, buy, {200}, {5}};
    const auto result = dest.apply(sweep, [&](const book::trade& trade) noexcept {
        CHECK(trade.execution_price.value == next && trade.maker.value == next++);
    });
    CHECK(next == 110 && result.remaining.value == 1);
    CHECK(pure.apply(sweep) == result && dest.capture() == pure.capture());
    CHECK(dest.step_toward({98}) == step{{101}, false, 1, 0});
    CHECK(dest.step_toward({98}) == step{{100}, false, 1, 0});
    CHECK(dest.step_toward({98}).reached);
    CHECK(dest.best_bid()->value == 200 && !dest.best_ask());
}

template <order_storage Storage>
void migrating_queue() {
    using book = order_book_with<2, 3, {.storage = Storage, .window = window_mode::manual}>;
    using order = book::limit_order;
    using step = book::window_step;
    book actual({32, {100}, 8, Storage == order_storage::shared_blocks ? 32U : 0U});
    CHECK(actual.order_slots() == 32);
    for (u64 i = 0; i < 32; ++i) {
        CHECK(actual.apply(order{{i}, sell, {104}, {2}}).code == accepted);
    }
    CHECK(actual.apply(order{{50}, sell, {105}, {1}}).code == capacity_exceeded);
    for (u64 i : {0U, 15U, 31U}) {
        CHECK(actual.apply(cancel_order{{i}}).code == cancelled);
    }
    const auto before = actual.capture();
    CHECK(actual.step_toward({130}) == step{{105}, false, 0, 1});
    CHECK(actual.capture() == before);
    for (u64 i : {1U, 16U, 30U}) {
        CHECK(actual.apply(cancel_order{{i}}).code == cancelled);
    }
    CHECK(actual.apply(order{{0}, sell, {104}, {3}}).code == accepted);
    CHECK(actual.apply(order{{99}, buy, {104}, {1}}).filled.value == 1);
    CHECK(actual.find({2})->amount.value == 1);
    CHECK(actual.step_toward({90}) == step{{104}, false, 1, 0});
    const auto expected = actual.capture();
    std::size_t n = 0;
    const auto result =
        actual.apply(order{{99}, buy, {104}, {55}}, [&](const typename book::trade& t) noexcept {
            CHECK(n < expected.orders.size() && t.maker == expected.orders[n].id);
            CHECK(t.amount == expected.orders[n++].amount);
        });
    CHECK(n == 27 && result.remaining.value == 1 && actual.size() == 1);
}

void tracking_clock() {
    using book = sliding_book<window_mode::adaptive>;
    using order = book::limit_order;
    book actual({2, {}, 16});
    CHECK(actual.apply(order{{1}, buy, {100}, {1}}).code == accepted);
    CHECK(actual.apply(order{{2}, sell, {101}, {500}}).code == accepted);
    const order partial{{3}, buy, {101}, {1}};
    for (unsigned i = 3; i <= 192; ++i) {
        CHECK(!actual.window_target() && actual.window_start().value == 0);
        CHECK(actual.apply(cancel_order{{99}}).code == unknown_id);
        CHECK(actual.apply(order{{4}, buy, {50}, {1}}).code == capacity_exceeded);
        CHECK(actual.apply(order{{2}, buy, {0}, {0}}).code == invalid_price);
        CHECK(actual.apply(order{{1}, sell, {101}, {1}}).code == duplicate_id);
        CHECK(actual.apply(partial).filled.value == 1);
    }
    CHECK(actual.window_start().value == 85 && actual.window_target()->value == 92);
    const auto in_flight = actual.capture();
    CHECK(actual.restore(in_flight) == snapshot_error::not_empty);
    CHECK(actual.window_start().value == 85 && actual.window_target()->value == 92);
    pure_book tree({2});
    CHECK(tree.restore(in_flight) == snapshot_error::none && tree.capture() == in_flight);
    book destination({2, {71}, 16});
    CHECK(destination.restore(tree.capture()) == snapshot_error::none);
    CHECK(destination.window_start().value == 71 && !destination.window_target());
    CHECK(actual.apply(cancel_order{{99}}).code == unknown_id);
    CHECK(actual.window_start().value == 85 && actual.window_target()->value == 92);
    CHECK(actual.apply(partial).filled.value == 1);
    CHECK(actual.window_start().value == 86 && actual.window_target()->value == 92);
    CHECK(actual.apply(partial).filled.value == 1);
    CHECK(actual.window_start().value == 92 && !actual.window_target());
    CHECK(actual.apply(cancel_order{{1}}).code == cancelled);
    CHECK(actual.apply(cancel_order{{2}}).code == cancelled);
    default_book original({2, {1000}, 3});
    CHECK(original.apply(order{{1}, buy, {200}, {1}}).code == accepted);
    CHECK(original.apply(order{{2}, sell, {201}, {500}}).code == accepted);
    auto state = original.capture();
    auto bad = state;
    bad.orders.back().id = {1};
    CHECK(actual.restore(bad) == snapshot_error::duplicate_id && actual.empty());
    CHECK(actual.window_start().value == 92 && !actual.window_target());
    CHECK(actual.restore(state) == snapshot_error::none && actual.capture() == state);
    for (unsigned i = 1; i <= 192; ++i) {
        CHECK(actual.window_start().value == 92);
        CHECK(actual.apply(order{{3}, buy, {201}, {1}}).filled.value == 1);
    }
    CHECK(actual.window_start().value == 185 && actual.window_target()->value == 192);
    CHECK(actual.apply(cancel_order{{1}}).code == cancelled);
    CHECK(actual.window_start().value == 185 && !actual.window_target());
}

void failed_restore_clock() {
    using book = sliding_book<window_mode::adaptive, u64, tracking_options{5, 1}>;
    using order = book::limit_order;
    book actual({2, {10}, 16});
    CHECK(actual.apply(order{{1}, buy, {12}, {1}}).code == accepted);
    CHECK(actual.apply(cancel_order{{1}}).code == cancelled);
    auto header = actual.metadata();
    header.order_count = 2;
    const std::array invalid{order{{1}, buy, {12}, {1}}, order{{1}, sell, {14}, {1}}};
    CHECK(actual.restore(header, invalid) == snapshot_error::duplicate_id);
    CHECK(actual.empty() && actual.window_start().value == 10);
    // The failed rebuild must preserve the first two successes on the clock.
    CHECK(actual.apply(order{{2}, buy, {100}, {1}}).code == accepted);
    CHECK(actual.apply(order{{3}, sell, {101}, {10}}).code == accepted);
    CHECK(actual.window_start().value == 10 && !actual.window_target());
    CHECK(actual.apply(order{{4}, buy, {101}, {1}}).filled.value == 1);
    CHECK(actual.window_start().value == 85 && actual.window_target()->value == 92);
}

template <class Key>
void tracking_decisions() {
    detail::window_tracker<Key, tracking_options{1, 2}> tracker;
    const auto sample = [&](Key b, Key a) {
        return tracker.observe(100, 16, b, a);
    };
    CHECK(!sample(104, 105) && !sample(111, 112)); // Inclusive inner bounds.
    CHECK(!sample(200, 201) && !sample(104, 105));
    CHECK(!sample(200, 201) && !sample(200, 205)); // Spread too large.
    CHECK(!sample(200, 204) && sample(200, 204) && tracker.target() == 194);
    CHECK(sample(205, 206) && tracker.target() == 194); // Below the retarget threshold.
    CHECK(sample(206, 207) && tracker.target() == 198);
    CHECK(!sample(50, 51) && !tracker.target()); // Reversal starts a new streak.
    CHECK(sample(50, 51) && tracker.target() == 42);
    CHECK(!sample(108, 109) && !tracker.target());
    CHECK(!sample(1, 2) && sample(1, 2) && tracker.target() == 0);
    CHECK(!sample(0, 2) && !tracker.target());
    const auto top = std::numeric_limits<Key>::max();
    CHECK(!sample(top - 1, top) && sample(top - 1, top) && tracker.target() == top - 15);
    CHECK(!tracker.observe(100, 3, 101, 102) && !tracker.target());
    if constexpr (sizeof(Key) == 16) {
        const Key hi = Key{1} << 64;
        CHECK(!sample(hi - 1, hi + 2) && sample(hi - 1, hi + 2) && tracker.target() == hi - 8);
    }
}

int main() {
    manual_window();
    migrating_queue<order_storage::flat>();
    migrating_queue<order_storage::shared_blocks>();
    tracking_clock();
    failed_restore_clock();
    tracking_decisions<u64>();
    tracking_decisions<u128>();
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
