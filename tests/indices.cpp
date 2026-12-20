#include "check.hpp"
#include <mazesoba/detail/grouped_id_index.hpp>
#include <mazesoba/detail/id_index.hpp>
#include <mazesoba/detail/price_index.hpp>

#include <random>
#include <set>
#include <vector>

using namespace mazesoba;

void bitmap_ranges() {
    for (const auto width :
         {0U, 1U, 2U, 7U, 63U, 64U, 65U, 201U, 4095U, 4096U, 4097U, 8192U, 262145U, 16777217U}) {
        detail::bitmap bits(width, std::pmr::get_default_resource());
        std::set<std::uint32_t> expected;
        const auto check = [&](unsigned first, unsigned last) {
            const auto begin = expected.lower_bound(first);
            const auto end = expected.lower_bound(last);
            CHECK(bits.best<false>(first, last) == (begin == end ? detail::none : *begin));
            CHECK(bits.best<true>(first, last) == (begin == end ? detail::none : *std::prev(end)));
            auto it = begin;
            bits.visit<false>(first, last, [&](auto i) { CHECK(it != end && *it++ == i); });
            CHECK(it == end);
            bits.visit<true>(first, last, [&](auto i) { CHECK(it != begin && *--it == i); });
            CHECK(it == begin);
        };
        check(0, width);
        for (auto i : {0U, 1U, 63U, 64U, 65U, 4095U, 4096U, 262143U, 262144U, width - 1}) {
            if (i < width) {
                bits.set(i);
                expected.insert(i);
            }
        }
        for (unsigned first = 0; first <= width && width <= 201; ++first) {
            for (auto last = first; last <= width; ++last) {
                check(first, last);
            }
        }
        std::mt19937 rng(width);
        for (unsigned i = 0; i < 500 && width; ++i) {
            const auto bit = static_cast<unsigned>(rng() % width);
            if (expected.erase(bit)) {
                bits.reset(bit);
            } else {
                bits.set(bit);
                expected.insert(bit);
            }
            const auto other = static_cast<unsigned>(rng() % (width + 1));
            check(std::min(bit, other), std::max(bit, other));
            check(bit, bit + 1);
            check(0, width);
        }
        // Any physical bit can be best at a suitable head. Pop in both
        // directions, including wraparound and the last bit of each layer.
        while (!expected.empty()) {
            const auto at = expected.lower_bound(static_cast<unsigned>(rng() % width));
            const auto bit = at == expected.end() ? *expected.begin() : *at;
            const auto after = expected.erase(expected.find(bit));
            const auto next = expected.empty()          ? detail::none
                              : after == expected.end() ? *expected.begin()
                                                        : *after;
            const auto prev = expected.empty()            ? detail::none
                              : after == expected.begin() ? *expected.rbegin()
                                                          : *std::prev(after);
            CHECK(bits.pop_circular<true>(bit, width) == prev);
            bits.set(bit);
            CHECK(bits.pop_circular<false>(bit, width) == next);
            check(0, width);
        }
    }
}

void bitmap_test() {
    constexpr std::uint32_t width = 64 * 64 * 64 + 65;
    for (const auto count : {0U, 1U, 63U, 64U, 65U, 4096U, 4097U, width}) {
        detail::bitmap bits(count, std::pmr::get_default_resource());
        std::set<std::uint32_t> expected;
        auto compare = [&] {
            CHECK(bits.best<false>() == (expected.empty() ? detail::none : *expected.begin()));
            CHECK(bits.best<true>() == (expected.empty() ? detail::none : *expected.rbegin()));
            std::vector<std::uint32_t> found;
            bits.visit<false>([&](auto bit) { found.push_back(bit); });
            CHECK(std::ranges::equal(found, expected));
            found.clear();
            bits.visit<true>([&](auto bit) { found.push_back(bit); });
            CHECK(std::equal(found.begin(), found.end(), expected.rbegin(), expected.rend()));
        };
        compare();
        for (auto i : {0U, 1U, 63U, 64U, 65U, 4095U, 4096U, 262143U, 262144U, count - 1}) {
            if (i < count) {
                expected.insert(i);
                bits.set(i);
                compare();
            }
        }
        while (!expected.empty()) {
            bits.reset(*expected.begin());
            expected.erase(expected.begin());
            compare();
        }
        std::mt19937 random(count);
        for (unsigned i = 0; i < std::min(count, 2000U); ++i) {
            const auto bit = static_cast<std::uint32_t>(random() % count);
            bits.set(bit);
            expected.insert(bit);
        }
        while (!expected.empty()) {
            if (random() & 1) {
                const auto bit = *expected.begin();
                expected.erase(bit);
                CHECK(bits.pop_best<false>(bit) ==
                      (expected.empty() ? detail::none : *expected.begin()));
            } else {
                const auto bit = *expected.rbegin();
                expected.erase(bit);
                CHECK(bits.pop_best<true>(bit) ==
                      (expected.empty() ? detail::none : *expected.rbegin()));
            }
            CHECK(bits.best<false>() == (expected.empty() ? detail::none : *expected.begin()));
            CHECK(bits.best<true>() == (expected.empty() ? detail::none : *expected.rbegin()));
        }
    }
}

template <class Table>
void id_test() {
    struct entry {
        order_id id;
    };
    constexpr std::uint32_t n = 1024;
    std::vector<entry> orders(n);
    Table table(n, std::pmr::get_default_resource());
    std::mt19937_64 random(0x1251);
    const auto lookup = [&](order_id id) {
        return table.lookup(id, orders);
    };
    auto add = [&](std::uint32_t slot, order_id id) {
        orders[slot].id = id;
        const auto where = lookup(id);
        CHECK(where.slot == detail::none);
        table.insert(where, slot);
    };
    // These IDs have identical low 32 hash bits. Deleting one must
    // preserve the other even though their fingerprints are identical.
    constexpr order_id collision{0x65768ab95889ba95ULL};
    add(0, {0});
    add(1, collision);
    CHECK(lookup({0}).hash == lookup(collision).hash);
    CHECK(lookup({0}).slot == 0 && lookup(collision).slot == 1);
    if constexpr (requires { table.home_candidate(0); }) {
        // A hint may see the first matching tag instead of the requested ID.
        CHECK(table.home_candidate(detail::mix_id(collision)) == 0);
    }
    table.erase(lookup({0}).bucket, orders);
    CHECK(lookup({0}).slot == detail::none && lookup(collision).slot == 1);
    if constexpr (requires { table.home_candidate(0); }) {
        CHECK(table.home_candidate(detail::mix_id(collision)) == 1);
    }
    table.clear();
    for (std::uint32_t i = 0; i < n; ++i) {
        add(i, {std::uint64_t{i} << 48});
    }
    for (unsigned round = 0; round < 100000; ++round) {
        const auto i = static_cast<std::uint32_t>(random() % n);
        const auto old = orders[i].id;
        const auto where = lookup(old);
        CHECK(where.slot == i);
        table.erase(where.bucket, orders);
        CHECK(lookup(old).slot == detail::none);
        add(i, {random()});
    }
    for (std::uint32_t i = 0; i < n; ++i) {
        CHECK(lookup(orders[i].id).slot == i);
    }
}

void grouped_collisions() {
    struct entry {
        order_id id;
        detail::maker_hint<maker_lookup::home_lane> lane;
        detail::maker_hint<maker_lookup::bucket> bucket;
    };
    constexpr std::uint32_t n = 512;
    auto* resource = std::pmr::get_default_resource();
    detail::grouped_id_index<> native(n, resource);
    detail::grouped_id_index<false> scalar(n, resource);
    std::vector<entry> orders(n);
    std::vector<order_id> keys;
    // Start in the last group. Force wraparound and overflow counts
    // above 255, including holes ahead of displaced live keys.
    constexpr auto mask = std::bit_ceil((n + 5) / 6) - 1;
    for (std::uint64_t id = 0; keys.size() < 2 * n; ++id) {
        if ((detail::mix_id({id}) & mask) == mask) {
            keys.push_back({id});
        }
    }
    const auto lookup = [&](order_id id) {
        const auto a = native.lookup(id, orders);
        const auto b = scalar.lookup(id, orders);
        CHECK(a.slot == b.slot && a.hash == b.hash && a.bucket == b.bucket);
        return a;
    };
    const auto add = [&](std::uint32_t slot) {
        const auto where = lookup(keys[slot]);
        CHECK(where.slot == detail::none);
        orders[slot] = {keys[slot], native.hint<maker_lookup::home_lane>(where),
                        native.hint<maker_lookup::bucket>(where)};
        CHECK((orders[slot].lane.lane == 0xff) == ((where.bucket >> 4) != mask));
        native.insert(where, slot);
        scalar.insert(where, slot);
    };
    const auto erase = [&](std::uint32_t slot) {
        const auto where = lookup(keys[slot]);
        CHECK(where.slot == slot);
        const auto& entry = orders[slot];
        CHECK(native.maker_bucket(slot, entry.id, entry.bucket) == where.bucket);
        CHECK(native.maker_bucket(slot, entry.id, entry.lane) == where.bucket);
        CHECK(native.maker_bucket<maker_lookup::by_slot>(slot, entry.id, {}) == where.bucket);
        native.erase(where.bucket, orders);
        scalar.erase(where.bucket, orders);
        CHECK(lookup(keys[slot]).slot == detail::none);
    };
    for (std::uint32_t i = 0; i < n; ++i) {
        add(i);
    }
    // With all home lanes cleared, hints must stop even though the
    // displaced orders remain reachable by ordinary lookup.
    for (std::uint32_t i = 0; i < 12; ++i) {
        erase(i);
    }
    for (std::uint32_t i = 12; i < n; ++i) {
        CHECK(lookup(keys[i]).slot == i);
        const auto hash = detail::mix_id(keys[i]);
        CHECK(native.home_candidate(hash) == detail::none);
        CHECK(scalar.home_candidate(hash) == detail::none);
    }
    for (std::uint32_t i = 0; i < 12; ++i) {
        add(i);
    }
    std::mt19937 rng(4312);
    for (unsigned round = 0; round < 10000; ++round) {
        const auto i = static_cast<std::uint32_t>(rng() % n);
        erase(i);
        if (round % 250 == 0) {
            for (std::uint32_t j = 0; j < n; ++j) {
                CHECK(lookup(keys[j]).slot == (j == i ? detail::none : j));
            }
        }
        std::swap(keys[i], keys[n + rng() % n]);
        add(i);
    }
    for (std::uint32_t i = 0; i < n; ++i) {
        erase(i);
    }
    for (std::uint32_t i = 0; i < n; ++i) {
        add(i);
    }
    native.clear();
    scalar.clear();
    for (const auto id : keys) {
        CHECK(lookup(id).slot == detail::none);
    }
}

void bucket_boundary() {
    using table = detail::grouped_id_index<>;
    using hint = detail::maker_hint<maker_lookup::bucket>;
    static_assert(sizeof(hint) == 3 && sizeof(detail::maker_hint<maker_lookup::home_lane>) == 1);
    constexpr auto limit = 6U * hint::max_groups;
    static_assert(table::group_count(limit) == hint::max_groups);
    static_assert(table::group_count(limit + 1) == hint::max_groups * 2);
    table small(1, std::pmr::get_default_resource());
    constexpr auto last = ((hint::max_groups - 1) << 4) | 11;
    CHECK(small.hint<maker_lookup::bucket>({last, detail::none, 1}).value() == last);
}

template <side Side, bool Hybrid, tree_kind Tree>
void prices() {
    using key = uint128_t;
    constexpr auto high = key{1} << 100;
    constexpr key start = high - 1;
    detail::price_index<key, Hybrid, Tree> prices(100, Hybrid ? start : 0, Hybrid ? 65 : 0,
                                                  std::pmr::get_default_resource());
    constexpr key keys[] = {1,
                            high - 2,
                            start,
                            high,
                            start + 63,
                            start + 64,
                            start + 65,
                            start + (key{1} << 64),
                            std::numeric_limits<key>::max()};
    constexpr std::uint32_t size = std::size(keys);
    for (std::uint32_t i = 0; i < size; ++i) {
        CHECK(prices.template get_or_insert<Side>(keys[i], [i] { return i; }) == i);
        CHECK(prices.template get_or_insert<Side>(keys[i], [] { return detail::none; }) == i);
    }
    auto j = 0U;
    auto slot = [](auto i) {
        return Side == side::buy ? size - 1 - i : i;
    };
    prices.template visit<Side>([&](auto actual) { CHECK(actual == slot(j++)); });
    CHECK(j == size);
    for (std::uint32_t i = 0; i < size; ++i) {
        CHECK(prices.template best<Side>() == slot(i));
        const auto next = prices.template pop_best<Side>(keys[slot(i)]);
        CHECK(next == (i + 1 == size ? detail::none : slot(i + 1)));
    }
    CHECK(prices.template best<Side>() == detail::none);
}

template <side Side>
void check_price_indices() {
    prices<Side, true, tree_kind::bplus>();
    prices<Side, false, tree_kind::bplus>();
    prices<Side, true, tree_kind::btree>();
    prices<Side, false, tree_kind::btree>();
}

int main() {
    bitmap_ranges();
    bitmap_test();
    id_test<detail::id_index>();
    id_test<detail::grouped_id_index<>>();
    id_test<detail::grouped_id_index<false>>();
    grouped_collisions();
    bucket_boundary();
    check_price_indices<side::buy>();
    check_price_indices<side::sell>();
}
