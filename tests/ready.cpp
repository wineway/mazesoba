#include "check.hpp"
#include "reference.hpp"
#include <mazesoba/order_book.hpp>

#include <random>

namespace {
using namespace mazesoba;
using u64 = std::uint64_t;
using enum side;

template <class Book, prefetch_schedule Schedule>
concept supports = requires(Book& book, std::span<const typename Book::command> input) {
    book.template apply_ready<hash_mode::simd, Schedule>(input, [](const auto&) noexcept {});
};

static_assert(!supports<order_book<2, 3>, prefetch_schedule::two_stage>);
static_assert(!supports<order_book<2, 3>, prefetch_schedule::three_stage>);

template <class Book>
auto commands() {
    using order = typename Book::limit_order;
    constexpr auto max = std::numeric_limits<u64>::max();
    // Force reuse across the first block boundary, a partial fill, a sweep,
    // a residual and a rejection that must not stop the following commands.
    std::vector<typename Book::command> log{order{{0}, sell, {10}, {3}},
                                            order{{1}, sell, {10}, {2}},
                                            order{{max}, buy, {10}, {2}},
                                            order{{0}, buy, {12}, {4}},
                                            cancel_order{{max}},
                                            order{{max}, buy, {10}, {4}},
                                            order{{0}, sell, {11}, {1}},
                                            cancel_order{{0}},
                                            order{{0}, sell, {10}, {1}},
                                            cancel_order{{1}},
                                            order{{1}, buy, {20}, {0}},
                                            order{{1}, buy, {0}, {2}},
                                            order{{1}, static_cast<side>(255), {20}, {1}}};
    std::mt19937_64 rng(4312);
    for (unsigned i = 0; i < 4096; ++i) {
        const order_id id{i % 3 == 0 ? rng() : rng() % 16};
        if (rng() % 5 == 0) {
            log.emplace_back(cancel_order{id});
        } else {
            log.emplace_back(order{id, rng() & 1 ? buy : sell, {rng() % 30 + 1}, {rng() % 9 + 1}});
        }
    }
    return log;
}

template <hash_mode Mode, prefetch_schedule Schedule, class Book>
void compare_batch(Book& book, reference::model<Book>& model,
                   std::span<const typename Book::command> part) {
    using result = typename Book::apply_result;
    using trade = typename Book::trade;
    using event = std::variant<result, trade>;
    std::vector<event> expected;
    for (const auto& cmd : part) {
        const auto [out, trades] = std::visit([&](auto item) { return model.apply(item); }, cmd);
        expected.insert(expected.end(), trades.begin(), trades.end());
        expected.emplace_back(out);
    }
    std::size_t i = 0;
    const auto consume = [&](const auto& item) noexcept {
        CHECK(i < expected.size() && expected[i++] == event{item});
    };
    book.template apply_ready<Mode, Schedule>(part, consume, consume);
    CHECK(i == expected.size());
    CHECK(book.capture().orders == model.orders());
}

template <hash_mode Mode, prefetch_schedule Schedule, class Book>
void compare(std::span<const typename Book::command> log) {
    Book book({9});
    reference::model<Book> model(book.capacity());
    // Include all short tails, exact blocks, empty spans and buffer reuse.
    for (std::size_t size = 16; !log.empty(); size = (size + 1) % 42) {
        const auto part = log.first(std::min(size, log.size()));
        compare_batch<Mode, Schedule>(book, model, part);
        log = log.subspan(part.size());
    }
}

template <order_storage Storage, maker_lookup Maker>
void staged_reuse() {
    using book =
        order_book_with<2, 3, {.ids = id_index_kind::grouped, .maker = Maker, .storage = Storage}>;
    using order = book::limit_order;
    constexpr order_id collision{0x65768ab95889ba95ULL}; // Same low hash bits as ID 0.
    constexpr order_id last{std::numeric_limits<u64>::max()};
    for (std::size_t n : {31U, 32U, 33U, 39U, 40U, 41U, 63U, 64U, 65U, 511U, 512U, 513U}) {
        book source({32});
        reference::model<book> model(source.capacity());
        for (auto id : {order_id{0}, collision, order_id{2}, order_id{3}, last}) {
            const order maker{id, sell, {10}, {2}};
            CHECK(source.apply(maker) == model.apply(maker).first);
        }
        book restored({32});
        CHECK(restored.restore(source.capture()) == snapshot_error::none);
        // Change the owner of a slot between hints and again before execution.
        // Vary the alignment of the suffix across all three hash buffers.
        std::vector<typename book::command> input(n - 13, cancel_order{{99}});
        input.insert(input.end(),
                     {cancel_order{collision}, order{collision, sell, {11}, {2}}, cancel_order{{2}},
                      order{{2}, sell, {10}, {1}}, order{{4}, buy, {10}, {3}},
                      order{{0}, sell, {12}, {2}}, cancel_order{last}, cancel_order{{3}},
                      cancel_order{{0}}, cancel_order{collision}, order{{0}, buy, {10}, {2}},
                      cancel_order{{2}}, cancel_order{{0}}});
        compare_batch<hash_mode::simd, prefetch_schedule::three_stage>(restored, model, input);
        CHECK(restored.empty());
    }
}

template <class Book>
void check() {
    const auto log = commands<Book>();
    const std::span input(log);
    for (std::size_t i = 0; i < input.size(); i += 8) {
        const auto part = input.subspan(i, std::min<std::size_t>(8, input.size() - i));
        detail::hash_block scalar{}, simd{};
        detail::prepare_hashes<hash_mode::scalar>(part, scalar);
        detail::prepare_hashes<hash_mode::simd>(part, simd);
        CHECK(scalar == simd);
        for (std::size_t j = 0; j < part.size(); ++j) {
            CHECK(scalar[j] ==
                  std::visit([](auto item) { return detail::mix_id(item.id); }, part[j]));
        }
    }
    compare<hash_mode::scalar, prefetch_schedule::block, Book>(input);
    compare<hash_mode::scalar, prefetch_schedule::staggered, Book>(input);
    compare<hash_mode::simd, prefetch_schedule::block, Book>(input);
    compare<hash_mode::simd, prefetch_schedule::staggered, Book>(input);
    if constexpr (Book::id_policy == id_index_kind::grouped) {
        compare<hash_mode::scalar, prefetch_schedule::two_stage, Book>(input);
        compare<hash_mode::simd, prefetch_schedule::two_stage, Book>(input);
        compare<hash_mode::scalar, prefetch_schedule::three_stage, Book>(input);
        compare<hash_mode::simd, prefetch_schedule::three_stage, Book>(input);
    }
}

template <hash_mode Mode, prefetch_schedule Schedule, class Book>
void sliding() {
    using order = typename Book::limit_order;
    using result = typename Book::apply_result;
    using trade = typename Book::trade;
    using event = std::variant<result, trade>;
    Book direct({9, {300}, 17});
    Book batched({9, {300}, 17});
    reference::model<Book> model(9);
    auto input = commands<Book>();
    input.insert(input.begin(),
                 {order{{80}, buy, {12}, {1}}, order{{81}, sell, {13}, {1}},
                  order{{82}, buy, {11}, {1}}, cancel_order{{89}}, order{{83}, sell, {14}, {1}},
                  cancel_order{{82}}, order{{84}, buy, {11}, {1}}, cancel_order{{84}},
                  order{{85}, buy, {14}, {3}}});
    std::span<const typename Book::command> rest(input);
    unsigned moves = 0;
    for (unsigned length = 8; !rest.empty(); length = (length + 7) % 37) {
        const auto part = rest.first(std::min<std::size_t>(length, rest.size()));
        std::vector<event> expected;
        for (const auto& cmd : part) {
            const auto [out, trades] =
                std::visit([&](auto item) { return model.apply(item); }, cmd);
            const auto before = direct.window_start();
            std::size_t i = 0;
            const auto actual = direct.apply(cmd, [&](const trade& fill) noexcept {
                CHECK(i < trades.size() && trades[i++] == fill);
                expected.emplace_back(fill);
            });
            CHECK(i == trades.size() && actual == out);
            CHECK(direct.capture().orders == model.orders());
            moves += before != direct.window_start();
            expected.emplace_back(out);
        }
        std::size_t i = 0;
        const auto consume = [&](const auto& item) noexcept {
            CHECK(i < expected.size() && expected[i++] == event{item});
        };
        batched.template apply_ready<Mode, Schedule>(part, consume, consume);
        CHECK(i == expected.size() && batched.capture() == direct.capture());
        CHECK(batched.window_start() == direct.window_start());
        CHECK(batched.window_target() == direct.window_target());
        rest = rest.subspan(part.size());
    }
    CHECK(moves > 10);
}
} // namespace

int main() {
    constexpr tree_options options{
        .simd_search = true, .masked_shifts = true, .split_prices = true};
    check<order_book<2, 3>>();
    check<order_book<2, 3, u64, uint128_t, false, tree_kind::btree, id_index_kind::grouped, options,
                     maker_lookup::bucket>>();
    check<order_book<2, 3, uint128_t, u64, false>>();
    check<order_book<2, 3, uint128_t, uint128_t, true, tree_kind::bplus, id_index_kind::grouped,
                     options, maker_lookup::home_lane>>();
    staged_reuse<order_storage::flat, maker_lookup::bucket>();
    staged_reuse<order_storage::shared_blocks, maker_lookup::by_slot>();
    staged_reuse<order_storage::exclusive_blocks, maker_lookup::by_id>();
    using adaptive =
        order_book<2, 3, uint128_t, u64, true, tree_kind::bplus, id_index_kind::grouped, options,
                   maker_lookup::bucket, default_order_storage, window_mode::adaptive,
                   tracking_options{2, 2}>;
    sliding<hash_mode::scalar, prefetch_schedule::block, adaptive>();
    sliding<hash_mode::scalar, prefetch_schedule::staggered, adaptive>();
    sliding<hash_mode::simd, prefetch_schedule::block, adaptive>();
    sliding<hash_mode::simd, prefetch_schedule::staggered, adaptive>();
    sliding<hash_mode::scalar, prefetch_schedule::two_stage, adaptive>();
    sliding<hash_mode::simd, prefetch_schedule::three_stage, adaptive>();
}
