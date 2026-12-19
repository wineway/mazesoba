#include "check.hpp"
#include <mazesoba/detail/node_keys.hpp>

#include <algorithm>
#include <array>
#include <limits>
#include <random>

#ifdef __linux__
#include <memory>
#include <numeric>
#include <sys/mman.h>
#include <unistd.h>
#endif

using namespace mazesoba;
using u64 = std::uint64_t;

// Sort only the live prefix. Stale values can include exact matches.
template <class Key, std::size_t N>
void check_bounds() {
    std::mt19937_64 random(0x163ab);
    constexpr Key top = std::numeric_limits<Key>::max();
    constexpr Key mid = top / 2 + 1;
    constexpr Key word = Key{1} << (sizeof(Key) * 4);
    Key keys[N];
    constexpr tree_options split{.simd_search = true, .split_prices = true};
    detail::node_keys<Key, N, split> columns;
    static_assert(sizeof(columns) == sizeof(keys) && alignof(decltype(columns)) == alignof(Key));
    for (unsigned rep = 0; rep < 20; ++rep) {
        for (unsigned used = 0; used <= N; ++used) {
            for (auto& k : keys) {
                switch (rep % 6) {
                case 0:
                    k = random() % 23;
                    break;
                case 1:
                    k = mid - 60 + random() % 120;
                    break;
                case 2:
                    k = word - 10 + random() % 64;
                    break;
                case 3:
                    k = top - random() % 512;
                    break;
                case 4:
                    k = word * (random() % 4) + random() % word;
                    break;
                default:
                    k = (Key{random()} << (sizeof(Key) * 4)) | (random() % word);
                }
            }
            std::stable_sort(keys, keys + used);
            for (unsigned i = 0; i < N; ++i) {
                columns.set(i, keys[i]);
                CHECK(columns[i] == keys[i]);
            }
            auto check = [&](Key q) {
                const auto pos =
                    static_cast<unsigned>(std::lower_bound(keys, keys + used, q) - keys);
                CHECK(detail::scalar_lower_bound(keys, used, q) == pos);
                CHECK(detail::node_lower_bound<true>(keys, used, q) == pos);
                CHECK(columns.lower_bound(used, q) == pos);
            };
            for (Key q : std::array<Key, 8>{0, 1, top, mid - 1, mid, mid + 1, word - 1, word}) {
                check(q);
            }
            for (Key k : keys) {
                check(k);
                check(k + 1);
                check(k - 1);
            }
        }
    }
}

// Test every valid [first, last) pair, including empty moves, overlapping
// blocks and the slot at the very end of each physical array.
template <std::size_t N>
struct entries {
    u64 before = 12;
    u64 keys[N];
    detail::index slots[N];
    detail::index after = 57;
    bool operator==(const entries&) const = default;
};

template <bool Right, std::size_t N>
[[gnu::noinline]] void move_entries(entries<N>& a, unsigned first, unsigned last) {
    detail::shift_entries<Right, true>(a.keys, a.slots, first, last);
}

template <std::size_t N>
void check_shifts() {
    entries<N> original;
    for (unsigned i = 0; i < N; ++i) {
        original.keys[i] = (u64{i} << 40) + i;
        original.slots[i] = i * 5 + 1;
    }
    for (unsigned first = 0; first < N; ++first) {
        for (unsigned last = first; last < N; ++last) {
            auto check = [&]<bool Right>() {
                auto a = original;
                auto expected = original;
                move_entries<Right>(a, first, last);
                for (unsigned i = first; i < last; ++i) {
                    expected.keys[i + Right] = original.keys[i + !Right];
                    expected.slots[i + Right] = original.slots[i + !Right];
                }
                CHECK(a == expected);
            };
            check.template operator()<false>();
            check.template operator()<true>();
        }
    }
}

#ifdef __linux__
// A correct result can conceal a load past the end of an array. Put the
// last key or slot immediately before an inaccessible page, then repeat at
// the other edge. The two arrays deliberately have different alignments.
template <std::size_t N>
[[gnu::noinline]] void check_edges(u64 (&keys)[N], detail::index (&slots)[N]) {
    for (unsigned used = 0; used <= N; ++used) {
        std::iota(keys, keys + N, u64{1});
        std::iota(slots, slots + N, 1U);
        for (u64 query = 0; query <= N + 1; ++query) {
            const auto expected = std::lower_bound(keys, keys + used, query) - keys;
            CHECK(detail::node_lower_bound<true>(keys, used, query) == expected);
        }
        if (used < N) {
            detail::shift_entries<true, true>(keys, slots, 0, used);
            detail::shift_entries<false, true>(keys, slots, 0, used);
            for (unsigned i = 0; i < used; ++i) {
                CHECK(keys[i] == i + 1 && slots[i] == i + 1);
            }
        }
    }
}

template <std::size_t N>
void guard_pages() {
    const auto page = static_cast<std::size_t>(sysconf(_SC_PAGESIZE));
    auto* mem = static_cast<std::byte*>(
        mmap(nullptr, page * 5, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0));
    CHECK(mem != MAP_FAILED);
    CHECK(mprotect(mem + page, page, PROT_READ | PROT_WRITE) == 0);
    CHECK(mprotect(mem + 3 * page, page, PROT_READ | PROT_WRITE) == 0);
    struct prices {
        u64 data[N];
    };
    struct levels {
        detail::index data[N];
    };
    for (bool end : {false, true}) {
        auto* a = mem + page + (end ? page - sizeof(prices) : 0);
        auto* b = mem + 3 * page + (end ? page - sizeof(levels) : 0);
        auto* keys = std::construct_at(reinterpret_cast<prices*>(a));
        auto* slots = std::construct_at(reinterpret_cast<levels*>(b));
        check_edges(keys->data, slots->data);
        std::destroy_at(slots);
        std::destroy_at(keys);
    }
    CHECK(munmap(mem, page * 5) == 0);
}
#endif

int main() {
#ifdef __linux__
    guard_pages<8>();
    guard_pages<15>();
    guard_pages<31>();
    guard_pages<36>();
    guard_pages<40>();
    guard_pages<63>();
#endif
    check_shifts<3>();
    check_shifts<8>();
    check_shifts<15>();
    check_shifts<17>();
    check_shifts<31>();
    check_shifts<32>();
    check_shifts<40>();
    check_shifts<63>();
    check_shifts<64>();
    check_shifts<65>();
    check_bounds<u64, 3>();
    check_bounds<u64, 7>();
    check_bounds<u64, 8>();
    check_bounds<u64, 15>();
    check_bounds<u64, 20>();
    check_bounds<u64, 31>();
    check_bounds<u64, 40>();
    check_bounds<u64, 63>();
    check_bounds<u64, 64>();
    check_bounds<uint128_t, 7>();
    check_bounds<uint128_t, 31>();
    check_bounds<uint128_t, 36>();
    check_bounds<uint128_t, 65>();
}
