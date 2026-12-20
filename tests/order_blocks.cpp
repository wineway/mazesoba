#include "check.hpp"
#include "policies.hpp"

#include <algorithm>
#include <array>
#include <random>
#include <stdexcept>
#include <vector>

namespace {
using namespace mazesoba;
using enum order_storage;
using enum side;
using enum status;
using u32 = std::uint32_t;
using u64 = std::uint64_t;
using detail::none;

struct node {
    u32 next;
    u32 padding[7];
};

struct wide_node {
    u32 next;
    u32 padding[9];
};

// Keep one live lane in block zero. All masks in block one can then be
// exercised without reaching the compact pool's deferred-vacancy case.
void last_block_masks() {
    for (u32 lanes = 1; lanes <= 8; ++lanes) {
        const auto full = (1U << lanes) - 1;
        detail::order_blocks<node, true> pool(8 + lanes, std::pmr::get_default_resource());
        for (u32 holes = 0; holes <= full; ++holes) {
            pool.clear();
            CHECK(pool.acquire(none) == 0);
            u32 tail = none;
            for (u32 i = 0; i < lanes; ++i) {
                tail = pool.acquire(tail);
                CHECK(tail == 8 + i);
            }
            tail = none;
            for (u32 i = 0; i < lanes; ++i) {
                if (holes & (1U << i)) {
                    pool.release(8 + i);
                } else {
                    tail = 8 + i;
                }
            }
            // A completely empty block precedes borrowing from block zero.
            for (u32 i = 0; i < lanes; ++i) {
                if (holes & (1U << i)) {
                    tail = pool.acquire(tail);
                    CHECK(tail == 8 + i);
                }
            }
            CHECK(pool.acquire(tail) == 1);
        }
    }
}

// A reserved vacancy still looks occupied. A second release may change
// the very same mask, even when that block contains just two valid lanes.
void deferred_release() {
    for (u32 n : {10U, 16U, 514U}) {
        detail::order_blocks<node, true> pool(n, std::pmr::get_default_resource());
        for (u32 i = 0; i < n; ++i) {
            CHECK(pool.acquire(i % 8 ? i - 1 : none) == i);
        }
        pool.release(n - 1);
        CHECK(pool.acquire(0) == n - 1);
        pool.release(n - 1);
        pool.release(n - 2);
        CHECK(pool.acquire(none) == n - 2);
        CHECK(pool.acquire(n - 2) == n - 1);
        pool.release(1);
        pool.clear();
        CHECK(pool.acquire(none) == 0);
        CHECK(pool.acquire(0) == 1);
    }
}

template <bool Shared, class Node = node>
void placement() {
    detail::order_blocks<Node, Shared> pool(24, std::pmr::get_default_resource());
    const auto base = reinterpret_cast<std::uintptr_t>(&pool[0]);
    std::array<u32, 3> tail{none, none, none};
    for (u32 i = 0; i < 8; ++i) {
        for (u32 j = 0; j < tail.size(); ++j) {
            const auto slot = pool.acquire(tail[j]);
            CHECK(slot == j * 8 + i);
            CHECK(reinterpret_cast<std::uintptr_t>(&pool[slot]) == base + slot * sizeof(Node));
            if (!i) {
                CHECK(reinterpret_cast<std::uintptr_t>(&pool[slot]) % 64 == 0);
            } else {
                CHECK(&pool[slot] == &pool[tail[j]] + 1);
            }
            tail[j] = slot;
        }
    }

    // A different price can occupy a single hole only in shared mode.
    pool.release(3);
    const auto fourth = pool.acquire(none);
    CHECK(Shared ? fourth == 3 : fourth / 8 != 0);
    pool.release(fourth);
    pool.release(12);
    CHECK(pool.acquire(tail[0]) == 3);
    CHECK(pool.acquire(tail[1]) == 12);
    for (u32 i = 8; i < 16; ++i) {
        pool.release(i);
    }
    CHECK(pool.acquire(none) == 8);
    pool.clear();
    CHECK(pool.size() == 0 && pool.acquire(none) == 0);

    // Unused blocks and fully reclaimed blocks both take precedence over
    // borrowing a lane from a different price.
    CHECK(pool.acquire(none) == 8);
    pool.release(8);
    CHECK(pool.acquire(none) == 8);
    CHECK(pool.acquire(0) == 1);
    CHECK(pool.acquire(none) == 16);
    const auto another = pool.acquire(none);
    CHECK(Shared ? another == 2 : another == 24);
}

// Cross bitmap word boundaries, exercise every short final block and
// repeatedly reclaim arbitrary holes with one live order per price.
void pressure() {
    std::mt19937 rng(0xeda5e);
    constexpr u32 capacities[]{1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 31, 511, 512, 513, 32777};
    for (auto n : capacities) {
        detail::order_blocks<node, true> pool(n, std::pmr::get_default_resource());
        std::vector<u32> live;
        std::vector<bool> used(n);
        for (unsigned round = 0; round < 16; ++round) {
            while (live.size() < n) {
                const auto slot = pool.acquire(none);
                CHECK(slot < n && !used[slot]);
                used[slot] = true;
                live.push_back(slot);
            }
            CHECK(pool.size() == n);
            std::shuffle(live.begin(), live.end(), rng);
            const auto count = round % 3 == 0 ? n : 1 + rng() % n;
            for (u32 i = 0; i < count; ++i) {
                const auto slot = live.back();
                pool.release(slot);
                used[slot] = false;
                live.pop_back();
            }
            CHECK(pool.size() == live.size());
        }
        pool.clear();
        CHECK(pool.acquire(none) == 0);
    }
}

template <order_storage Storage>
using book = test::book<true, uint128_t, uint128_t, true, tree_kind::bplus, id_index_kind::grouped,
                        2, 3, Storage>;
using plain = order_book<2, 3, uint128_t, uint128_t, false, tree_kind::btree, id_index_kind::linear,
                         tree_options{}, maker_lookup::by_id, flat>;
static_assert(plain::storage_policy == flat);
static_assert(std::same_as<plain::snapshot, book<shared_blocks>::snapshot>);
static_assert(std::same_as<plain::command, book<exclusive_blocks>::command>);

template <order_storage Storage>
void fifo(std::size_t slots = 0) {
    using order = plain::limit_order;
    constexpr u32 n = 35;
    book<Storage> blocked({n, {100}, 1, slots});
    plain control({n});
    CHECK(blocked.capacity() == n && blocked.metadata() == control.metadata());
    auto apply = [&](const plain::command& cmd) {
        std::array<plain::trade, n> fills;
        unsigned expected = 0, seen = 0;
        const auto result =
            control.apply(cmd, [&](const auto& t) noexcept { fills[expected++] = t; });
        CHECK(blocked.apply(cmd, [&](const auto& t) noexcept {
            CHECK(seen < expected && t == fills[seen++]);
        }) == result);
        CHECK(seen == expected && blocked.capture() == control.capture());
        control.visit_orders([&](const order& o) { CHECK(blocked.find(o.id) == o); });
        return result;
    };
    for (u64 i = 0; i < n; ++i) {
        CHECK(apply(order{{i}, sell, {100 + i % 2}, {2}}).code == accepted);
    }
    CHECK(apply(order{{90}, sell, {102}, {1}}).code == capacity_exceeded);
    // Remove eight consecutive orders, a queue head, a tail and a middle
    // order. Reuse the IDs at the tail, then partially fill the new head.
    for (u64 i = 16; i < 32; i += 2) {
        CHECK(apply(cancel_order{{i}}).code == cancelled);
    }
    for (u64 i : {0U, 7U, 33U, 34U}) {
        CHECK(apply(cancel_order{{i}}).code == cancelled);
        CHECK(apply(order{{i}, sell, {100}, {2}}).code == accepted);
    }
    for (u64 i = 16; i < 32; i += 2) {
        CHECK(apply(order{{i}, sell, {101}, {2}}).code == accepted);
    }
    CHECK(apply(order{{100}, buy, {100}, {1}}).filled.value == 1);

    auto saved = blocked.capture();
    plain flat_copy({n});
    CHECK(flat_copy.restore(saved) == snapshot_error::none && flat_copy.capture() == saved);
    book<Storage> restored({n});
    auto invalid = saved;
    invalid.orders.back().id = saved.orders.front().id;
    CHECK(restored.restore(invalid) == snapshot_error::duplicate_id && restored.empty());
    CHECK(restored.restore(control.capture()) == snapshot_error::none);
    CHECK(restored.capture() == saved);

    // At full capacity a matching order can still leave a resting residual.
    const order take{{101}, buy, {101}, {2 * n}};
    CHECK(apply(take).remaining.value == 1);
    CHECK(restored.apply(take).remaining.value == 1 && restored.capture() == blocked.capture());
    CHECK(apply(cancel_order{{101}}).code == cancelled && blocked.empty());
}

template <order_storage Storage>
void invalid_budget(std::size_t capacity, std::size_t slots) {
    try {
        book<Storage> invalid({capacity, {}, 0, slots}, std::pmr::null_memory_resource());
        CHECK(false);
    } catch (const std::invalid_argument&) {
    }
}

void budgets() {
    static_assert(detail::default_shared_slots(1) == 3);
    static_assert(detail::default_shared_slots(1'000'000) == 2'500'000);
    static_assert(detail::default_shared_slots(1'717'986'917) == none - 2);
    static_assert(detail::default_shared_slots(1'717'986'919) == none);
    static_assert(detail::default_shared_slots(none) == none);

    using defaults = order_book<2, 3>;
    using shared = order_book<2, 3, u64, u64, true, tree_kind::bplus, id_index_kind::linear,
                              tree_options{}, maker_lookup::by_id, shared_blocks>;
    defaults standard({35});
    shared automatic({35}), compact({35, {}, 0, 35}), padded({35, {}, 0, 96});
    CHECK(standard.capacity() == 35 && standard.order_slots() == 35);
    CHECK(standard.memory().orders == 35 * defaults::order_node_bytes);
    CHECK(standard.metadata() == automatic.metadata());
    CHECK(automatic.capacity() == 35 && automatic.order_slots() == 88);
    CHECK(compact.order_slots() == 35 && padded.order_slots() == 96);
    CHECK(automatic.metadata() == compact.metadata() && automatic.metadata() == padded.metadata());
    const auto a = compact.memory(), b = automatic.memory(), c = padded.memory();
    CHECK(a.orders < b.orders && b.orders < c.orders);
    CHECK(standard.memory().total() - standard.memory().orders == b.total() - b.orders);
    CHECK(a.total() - a.orders == b.total() - b.orders);
    CHECK(c.total() - c.orders == b.total() - b.orders);
    CHECK(plain({35}).order_slots() == 35);
    CHECK(book<exclusive_blocks>({35}).order_slots() == 35 * 8);
    invalid_budget<flat>(35, 79);
    invalid_budget<shared_blocks>(35, 34);
    invalid_budget<shared_blocks>(35, std::size_t{none} + 1);
    invalid_budget<exclusive_blocks>(35, 79);
    invalid_budget<exclusive_blocks>(std::size_t{none} / 8 + 1, 0);
}
} // namespace

int main() {
    last_block_masks();
    deferred_release();
    placement<true>();
    placement<false>();
    placement<true, wide_node>();
    placement<false, wide_node>();
    pressure();
    fifo<shared_blocks>();
    fifo<shared_blocks>(35);
    fifo<shared_blocks>(79);
    fifo<exclusive_blocks>();
    budgets();
}
