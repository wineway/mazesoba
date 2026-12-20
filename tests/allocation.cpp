#include "check.hpp"
#include "policies.hpp"

#include <limits>
#include <memory_resource>
#include <new>

// The book may only allocate during construction. Deallocation must occur
// after unlocking the resource. Track actual bytes, including node padding.
class guarded_resource : public std::pmr::memory_resource {
public:
    bool locked{};
    std::size_t bytes{};
    std::size_t budget{std::numeric_limits<std::size_t>::max()};
    std::size_t rejected_bytes{}, rejected_alignment{};

private:
    void* do_allocate(std::size_t n, std::size_t alignment) override {
        CHECK(!locked);
        if (n > budget - bytes) {
            rejected_bytes = n;
            rejected_alignment = alignment;
            throw std::bad_alloc();
        }
        void* p = std::pmr::new_delete_resource()->allocate(n, alignment);
        bytes += n;
        return p;
    }
    void do_deallocate(void* p, std::size_t n, std::size_t alignment) override {
        CHECK(!locked && n <= bytes);
        bytes -= n;
        std::pmr::new_delete_resource()->deallocate(p, n, alignment);
    }
    bool do_is_equal(const std::pmr::memory_resource& r) const noexcept override {
        return this == &r;
    }
};

using namespace mazesoba;

// A maximum-size shared pool needs 2^32 physical lanes after padding.
// Reject the first allocation so the boundary test uses no large buffers.
template <class Q>
void largest_order_array() {
    using Book = test::book<false, std::uint64_t, Q, true, tree_kind::bplus, id_index_kind::linear,
                            2, 3, order_storage::shared_blocks>;
    guarded_resource resource;
    resource.budget = 0;
    try {
        Book book({1, {}, 0, detail::none}, &resource);
        CHECK(false);
    } catch (const std::bad_alloc&) {
        CHECK(resource.rejected_bytes == (std::size_t{1} << 32) * Book::order_node_bytes);
        CHECK(resource.rejected_alignment == 64);
    }
}

template <class P, class Q, tree_kind Kind, id_index_kind IdIndex, bool Tuned,
          order_storage Storage = default_order_storage>
void run() {
    using Book = test::book<Tuned, P, Q, true, Kind, IdIndex, 2, 3, Storage>;
    using Pure = test::book<Tuned, P, Q, false, Kind, IdIndex, 2, 3, Storage>;
    using order = typename Book::limit_order;
    guarded_resource resource;
    constexpr std::uint32_t capacity = 10000;
    std::size_t reservation;
    {
        Book book({capacity, {3001}, 4000}, &resource);
        constexpr auto slots = Storage == order_storage::shared_blocks ? capacity : 0;
        Pure restored({capacity, {}, 0, slots}, &resource);
        if constexpr (Storage == order_storage::shared_blocks) {
            CHECK(book.order_slots() == 25000 && restored.order_slots() == capacity);
        } else if constexpr (Storage == order_storage::flat) {
            CHECK(book.order_slots() == capacity && restored.order_slots() == capacity);
            CHECK(book.memory().orders == capacity * Book::order_node_bytes);
            CHECK(restored.memory().orders == book.memory().orders);
        }
        reservation = book.memory().total();
        CHECK(book.memory().dense_index > 0 && restored.memory().dense_index == 0);
        CHECK(restored.memory().sparse_index < book.memory().sparse_index);
        CHECK(resource.bytes == book.memory().total() + restored.memory().total());
        std::vector<order> stream(capacity);
        resource.locked = true;
        for (std::uint32_t i = 1; i <= capacity; ++i) {
            book.prefetch(order_id{i});
            CHECK(book.apply(order{{i}, side::sell, {i}, {1}}).code == status::accepted);
        }
        std::size_t count = 0;
        book.visit_orders([&](const order& ord) { stream[count++] = ord; });
        CHECK(count == capacity);
        CHECK(restored.restore(book.metadata(), stream) == snapshot_error::none);
        auto exercise = [](auto& test) {
            constexpr auto schedule =
                IdIndex == id_index_kind::linear
                    ? prefetch_schedule::staggered
                    : (Tuned ? prefetch_schedule::three_stage : prefetch_schedule::two_stage);
            std::array<typename Book::command, 37> batch;
            std::uint32_t cancelled = 0;
            for (std::uint32_t i = 1; i <= capacity;) {
                std::size_t n = 0;
                while (n < batch.size() && i <= capacity) {
                    batch[n++] = cancel_order{{i}};
                    i += 2;
                }
                test.template apply_ready<hash_mode::simd, schedule>(
                    std::span(batch).first(n), [&](const auto& result) noexcept {
                        CHECK(result.code == status::cancelled);
                        ++cancelled;
                    });
            }
            CHECK(cancelled == capacity / 2);
            for (std::uint32_t i = 1; i <= capacity; i += 2) {
                CHECK(test.apply(order{{i}, side::sell, {i}, {1}}).code == status::accepted);
            }
            std::uint32_t fills = 0;
            auto sweep = test.apply(order{{0}, side::buy, {capacity}, {capacity + 1}},
                                    [&](const auto& trade) noexcept {
                                        ++fills;
                                        CHECK(trade.maker.value == fills);
                                    });
            CHECK(fills == capacity && sweep.remaining.value == 1 && test.size() == 1);
            CHECK(test.apply(cancel_order{{0}}).code == status::cancelled);
            CHECK(test.empty());
        };
        exercise(book);
        exercise(restored);
        resource.locked = false;
    }
    CHECK(resource.bytes == 0);
    // A construction failure must unwind any successfully reserved pools.
    resource.budget = reservation - 1;
    try {
        Book too_large({capacity, {3001}, 4000}, &resource);
        CHECK(false);
    } catch (const std::bad_alloc&) {
        CHECK(resource.bytes == 0);
    }
}

template <class P, class Q>
void test_trees() {
    run<P, Q, tree_kind::bplus, id_index_kind::linear, false>();
    run<P, Q, tree_kind::bplus, id_index_kind::linear, true>();
    run<P, Q, tree_kind::btree, id_index_kind::linear, false>();
    run<P, Q, tree_kind::btree, id_index_kind::linear, true>();
    run<P, Q, tree_kind::bplus, id_index_kind::grouped, false>();
    run<P, Q, tree_kind::bplus, id_index_kind::grouped, true>();
    run<P, Q, tree_kind::btree, id_index_kind::grouped, false>();
    run<P, Q, tree_kind::btree, id_index_kind::grouped, true>();
}

void sliding_allocations() {
    using u64 = std::uint64_t;
    using manual = test::book<false, u64, u64, true, tree_kind::bplus, id_index_kind::linear, 2, 3,
                              default_order_storage, window_mode::manual>;
    using adaptive =
        test::book<false, u64, u64, true, tree_kind::bplus, id_index_kind::linear, 2, 3,
                   default_order_storage, window_mode::adaptive, tracking_options{1, 1}>;
    using order = manual::limit_order;
    guarded_resource resource;
    std::size_t bytes;
    {
        manual book({1'000'000, {}, 8192}, &resource);
        const auto usage = book.memory();
        bytes = usage.total();
        CHECK(usage.dense_index == 34'864 && usage.sparse_index == 26'954'240);
        CHECK(bytes == resource.bytes);
        resource.locked = true;
        for (u64 i = 1; i <= book.capacity(); ++i) {
            CHECK(book.apply(order{{i}, side::sell, {100'000 + i}, {1}}).code == status::accepted);
        }
        for (auto goal : {100'001U, 110'000U, 0U}) {
            for (u64 steps = 0;; ++steps) {
                CHECK(steps <= 2 * book.capacity());
                const auto result = book.step_toward({goal});
                CHECK(result.left <= 1 && result.entered <= 1);
                if (result.reached) {
                    break;
                }
            }
        }
        CHECK(book.memory().total() == bytes && book.size() == book.capacity());
        CHECK(book.apply(order{{0}, side::buy, {1'100'000}, {book.size()}}).filled.value ==
              book.capacity());
        CHECK(book.empty());
        resource.locked = false;
    }
    CHECK(resource.bytes == 0);
    {
        adaptive book({1'000'000, {}, 8192}, &resource);
        CHECK(book.memory().total() == bytes && resource.bytes == bytes);
        resource.locked = true;
        std::array<order, 2> state{order{{1}, side::buy, {50'000}, {1}},
                                   order{{2}, side::sell, {50'001}, {200}}};
        auto header = book.metadata();
        header.order_count = 2;
        CHECK(book.restore(header, state) == snapshot_error::none);
        CHECK(book.window_start().value == 0);
        std::array<adaptive::command, 32> batch;
        batch.fill(order{{3}, side::buy, {50'001}, {1}});
        book.apply_ready(batch, [](const auto& out) noexcept { CHECK(out.filled.value == 1); });
        CHECK(book.window_start().value == 50'000 - 4096);
        CHECK(book.apply(cancel_order{{1}}).code == status::cancelled);
        CHECK(book.apply(cancel_order{{2}}).code == status::cancelled);
        state.back().id = {1};
        CHECK(book.restore(header, state) == snapshot_error::duplicate_id);
        CHECK(book.empty() && book.window_start().value == 50'000 - 4096);
        resource.locked = false;
    }
    CHECK(resource.bytes == 0);
}

int main() {
    using u64 = std::uint64_t;
    using u128 = uint128_t;
    auto* old = std::pmr::set_default_resource(std::pmr::null_memory_resource());
    sliding_allocations();
    largest_order_array<u64>();
    largest_order_array<u128>();
    test_trees<u64, u64>();
    test_trees<u64, u128>();
    test_trees<u128, u64>();
    test_trees<u128, u128>();
    run<u64, u64, tree_kind::bplus, id_index_kind::linear, false, order_storage::shared_blocks>();
    run<u128, u128, tree_kind::btree, id_index_kind::grouped, true, order_storage::shared_blocks>();
    run<u128, u128, tree_kind::btree, id_index_kind::grouped, true,
        order_storage::exclusive_blocks>();
    std::pmr::set_default_resource(old);
}
