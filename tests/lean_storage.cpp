#include "check.hpp"
#include <mazesoba/detail/bitmap.hpp>
#include <mazesoba/detail/bplus_tree.hpp>
#include <mazesoba/detail/btree.hpp>
#include <mazesoba/detail/grouped_id_index.hpp>
#include <mazesoba/detail/id_index.hpp>
#include <mazesoba/detail/order_blocks.hpp>
#include <mazesoba/types.hpp>

#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iterator>
#include <memory_resource>
#include <numeric>
#include <random>
#include <set>
#include <string_view>
#include <type_traits>
#include <vector>

// Test-only observations below the order book API. Exact bucket numbers and
// live node counts catch representation drift before a public result changes.
namespace {
using namespace mazesoba;
using u32 = std::uint32_t;
using u64 = std::uint64_t;

template <class Key, bool Plus>
void tree_log(std::ostream& out) {
    constexpr tree_options options{
        .simd_search = true, .masked_shifts = true, .split_prices = true};
    constexpr auto bytes = sizeof(Key) == 8 ? 512 : 768;
    using tree_type = std::conditional_t<Plus, detail::bplus_tree<Key, bytes, options>,
                                         detail::btree<Key, bytes, options>>;
    constexpr u32 n = 1024;
    constexpr auto capacity = tree_type::node_capacity(n, 4);
    typename tree_type::arena arena(capacity, std::pmr::get_default_resource());
    tree_type tree;
    std::set<u32> keys;
    auto price = [](u32 i) -> Key {
        if constexpr (sizeof(Key) == 16) {
            return ((Key{1} << 127) + (Key{i / 19} << 64)) | i;
        } else {
            return (Key{1} << 63) - n / 2 + i;
        }
    };
    out << "T " << (Plus ? "bplus" : "btree") << ' ' << sizeof(Key) * 8 << ' ' << n << ' '
        << capacity << '\n';
    u32 steps = 0;
    auto check = [&](char op, u32 i) {
        const auto lo = tree.template best<false>(arena);
        const auto hi = tree.template best<true>(arena);
        CHECK(lo == (keys.empty() ? detail::none : *keys.begin()));
        CHECK(hi == (keys.empty() ? detail::none : *keys.rbegin()));
        CHECK(tree.find(arena, price(i)) == (keys.contains(i) ? i : detail::none));
        out << op << ' ' << i << ' ' << arena.size() << ' ' << lo << ' ' << hi << '\n';
        if (++steps % 128 == 0) {
            out << 'V';
            auto forward = keys.begin();
            tree.template visit<false>(arena, [&](u32 slot) {
                CHECK(forward != keys.end() && *forward++ == slot);
                out << ' ' << slot;
            });
            CHECK(forward == keys.end());
            auto reverse = keys.rbegin();
            tree.template visit<true>(
                arena, [&](u32 slot) { CHECK(reverse != keys.rend() && *reverse++ == slot); });
            CHECK(reverse == keys.rend());
            out << '\n';
        }
    };
    auto add = [&](u32 i) {
        CHECK(keys.insert(i).second);
        CHECK(tree.get_or_insert(arena, price(i), [i] { return i; }) == i);
        check('I', i);
    };
    auto erase = [&](u32 i) {
        CHECK(keys.erase(i) == 1);
        tree.erase(arena, price(i));
        check('E', i);
    };
    std::array<u32, n> perm{};
    std::iota(perm.begin(), perm.end(), 0U);
    for (auto i : perm) {
        add(i);
        CHECK(tree.get_or_insert(arena, price(i), [] { return detail::none; }) == i);
        check('H', i);
    }
    std::mt19937 random(0x51a7);
    std::shuffle(perm.begin(), perm.end(), random);
    for (u32 i = 0; i < n / 4; ++i)
        erase(perm[i]);
    for (u32 i = 0; i < n / 4; ++i)
        add(perm[i]);
    for (u32 j = 0; j < n; ++j) {
        auto pos = keys.begin();
        if (j % 3 == 0) {
            std::advance(pos, random() % keys.size());
            erase(*pos);
        } else if (j % 3 == 1) {
            const auto slot = *pos;
            tree.template pop_best<false>(arena);
            keys.erase(slot);
            check('L', slot);
        } else {
            const auto slot = *keys.rbegin();
            tree.template pop_best<true>(arena);
            keys.erase(slot);
            check('R', slot);
        }
    }
    CHECK(arena.size() == 0);
}

template <bool Grouped>
void id_log(std::ostream& out) {
    constexpr u32 n = 40;
    using table_type = std::conditional_t<Grouped, detail::grouped_id_index<>, detail::id_index>;
    using lane = detail::maker_hint<maker_lookup::home_lane>;
    using address = detail::maker_hint<maker_lookup::bucket>;
    struct entry {
        order_id id;
        lane home;
        address bucket;
    };
    std::array<entry, n> orders{};
    table_type table(n, std::pmr::get_default_resource());
    out << "D " << (Grouped ? "grouped" : "linear") << ' ' << n << '\n';
    auto probe = [&](char op, order_id id, u32 slot = detail::none) {
        const auto loc = table.lookup(id, orders);
        const u64 hash = detail::mix_id(id);
        CHECK(loc.hash == static_cast<u32>(hash));
        if (op == 'I') {
            CHECK(loc.slot == detail::none && slot < n);
            auto& e = orders[slot];
            e.id = id;
            if constexpr (Grouped) {
                e.home = table.template hint<maker_lookup::home_lane>(loc);
                e.bucket = table.template hint<maker_lookup::bucket>(loc);
            }
            table.insert(loc, slot);
        } else if (loc.slot != detail::none) {
            slot = loc.slot;
            CHECK(orders[slot].id == id);
        }
        out << op << ' ' << id.value << ' ' << slot << ' ' << loc.bucket << ' ' << hash;
        if constexpr (Grouped) {
            if (slot != detail::none) {
                const auto& e = orders[slot];
                CHECK(table.template maker_bucket<maker_lookup::by_slot>(slot, id, {}) ==
                      loc.bucket);
                CHECK(table.template maker_bucket<maker_lookup::home_lane>(slot, id, e.home) ==
                      loc.bucket);
                CHECK(table.template maker_bucket<maker_lookup::bucket>(slot, id, e.bucket) ==
                      loc.bucket);
                out << ' ' << unsigned{e.home.lane} << ' ' << e.bucket.value();
            }
        }
        out << '\n';
        if (op == 'E') {
            CHECK(loc.slot != detail::none);
            table.erase(loc.bucket, orders);
        }
    };
    // Equal low 32 bits need a full-ID comparison.
    const order_id collision{0x65768ab95889ba95ULL};
    probe('I', {}, 0);
    probe('I', collision, 1);
    probe('E', {});
    probe('Q', {});
    probe('E', collision);

    // Wrap from the last group to zero, then punch holes before live duplicates.
    std::array<order_id, n> ids{};
    u64 value = 0;
    for (u32 i = 0; i < n; ++i) {
        while ((detail::mix_id({++value}) & 127) != 127) {
        }
        ids[i] = {value};
        probe('I', ids[i], i);
    }
    for (u32 i = 0; i < n; i += 3)
        probe('E', ids[i]);
    for (auto id : ids)
        probe('Q', id);
    for (u32 i = 0; i < n; i += 3)
        probe('I', ids[i], n - i - 1);
    for (u32 i = 0; i < n; ++i)
        probe('E', ids[(i * 17) % n]);
    for (auto id : ids)
        probe('Q', id);
}

// Compare physical slot numbers as well as the logical book. The only node
// field used by the allocator is the link inside a reclaimed block.
void order_log(std::ostream& out, u32 n, u32 requested) {
    struct node {
        u32 next;
        u32 padding[7];
    };
    const auto slots = requested ? requested : detail::default_shared_slots(n);
    detail::order_blocks<node, true> pool(slots, std::pmr::get_default_resource());
    out << "O " << n << ' ' << requested << ' ' << pool.capacity() << '\n';
    std::vector<bool> live(slots);
    auto add = [&](u32 tail) {
        CHECK(pool.size() < n && (tail == detail::none || (tail < slots && live[tail])));
        const auto slot = pool.acquire(tail);
        CHECK(slot < slots && !live[slot]);
        live[slot] = true;
        out << "A " << tail << ' ' << slot << ' ' << pool.size() << '\n';
        return slot;
    };
    auto drop = [&](u32 slot) {
        CHECK(slot < slots && live[slot]);
        live[slot] = false;
        pool.release(slot);
        out << "F " << slot << ' ' << pool.size() << '\n';
    };
    // Distinct prices force the bitmap fallback. In a compact pool, first
    // consume the sole deferred vacancy, then flush one by removing twice.
    std::vector<u32> orders(n);
    for (auto& x : orders)
        x = add(detail::none);
    drop(orders[0]);
    // A live tail cannot offer a second lane while a vacancy is reserved.
    orders[0] = add(n > 1 ? orders[1] : detail::none);
    for (auto x : orders)
        drop(x);

    // Reopen the empty blocks in stack order, then punch holes and reuse
    // them through live tail hints, including a short final block.
    for (u32 i = 0; i < n; ++i)
        orders[i] = add(i % 8 ? orders[i - 1] : detail::none);
    for (u32 i = 1; i < n; i += 2)
        drop(orders[i]);
    for (u32 i = 1; i < n; i += 2)
        orders[i] = add(orders[i - 1]);

    if (n > 1) {
        // Flush a pending vacancy, then allocate with and without a tail.
        drop(orders[0]);
        drop(orders[1]);
        orders[0] = add(detail::none);
        orders[1] = add(orders[0]);
    }

    // Leave a vacancy across clear. Reopening must ignore old mask bytes.
    drop(orders[0]);
    pool.clear();
    std::fill(live.begin(), live.end(), false);
    out << "C " << pool.size() << '\n';
    for (auto& x : orders)
        x = add(detail::none);
    for (auto i = n; i > 0; --i)
        drop(orders[i - 1]);
    CHECK(pool.size() == 0 && std::none_of(live.begin(), live.end(), [](bool x) { return x; }));
}

void bitmap_log(std::ostream& out, u32 width) {
    detail::bitmap bits(width, std::pmr::get_default_resource());
    std::set<u32> live;
    out << "B " << width << '\n';
    auto check = [&](char op, u32 i) {
        const auto lo = bits.best<false>();
        const auto hi = bits.best<true>();
        CHECK(lo == (live.empty() ? detail::none : *live.begin()));
        CHECK(hi == (live.empty() ? detail::none : *live.rbegin()));
        out << op << ' ' << i << ' ' << lo << ' ' << hi << '\n';
    };
    check('Q', 0);
    for (u32 i : {0U, 1U, 63U, 64U, 65U, 4095U, 4096U, 262143U, 262144U, width - 1}) {
        if (i < width && live.insert(i).second) {
            bits.set(i);
            check('S', i);
        }
    }
    if (live.erase(1)) {
        bits.reset(1);
        check('Z', 1);
    }
    while (!live.empty()) {
        if (live.size() % 2) {
            const auto i = *live.begin();
            live.erase(i);
            const auto next = bits.pop_best<false>(i);
            CHECK(next == bits.best<false>());
            check('L', i);
        } else {
            const auto i = *live.rbegin();
            live.erase(i);
            const auto next = bits.pop_best<true>(i);
            CHECK(next == bits.best<true>());
            check('R', i);
        }
    }
}
} // namespace

int main(int argc, char** argv) {
    CHECK(argc == 3 && std::string_view(argv[1]) == "--lean-trace");
    std::ofstream file(argv[2]);
    CHECK(file);
    tree_log<u64, true>(file);
    tree_log<u64, false>(file);
    tree_log<uint128_t, true>(file);
    tree_log<uint128_t, false>(file);
    id_log<false>(file);
    id_log<true>(file);
    for (u32 width : {0U, 1U, 63U, 64U, 65U, 4096U, 4097U, 262145U, 16777217U})
        bitmap_log(file, width);
    for (u32 n : {1U, 2U, 3U, 4U, 5U, 6U, 7U, 8U, 9U, 15U, 16U, 17U, 511U, 512U, 513U, 32777U})
        order_log(file, n, n);
    for (u32 n : {4U, 35U, 513U})
        order_log(file, n, 0);
    order_log(file, 35, 36);
    order_log(file, 35, 79);
    file.close();
    CHECK(file);
}
