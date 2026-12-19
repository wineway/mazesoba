#include "check.hpp"
#include <mazesoba/detail/id_index.hpp>
#include <mazesoba/detail/price_index.hpp>

#include <random>
#include <set>
#include <vector>

using namespace mazesoba;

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

void id_test() {
    struct entry {
        order_id id;
    };
    constexpr std::uint32_t n = 1024;
    std::vector<entry> orders(n);
    detail::id_index table(n, std::pmr::get_default_resource());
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
    // These IDs have identical low 32 hash bits. Deleting the first
    // shifts the other into its bucket, without losing either identity.
    constexpr order_id collision{0x65768ab95889ba95ULL};
    add(0, {0});
    add(1, collision);
    CHECK(lookup({0}).hash == lookup(collision).hash);
    CHECK(lookup({0}).slot == 0 && lookup(collision).slot == 1);
    table.erase(lookup({0}).bucket, orders);
    CHECK(lookup({0}).slot == detail::none && lookup(collision).slot == 1);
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
    bitmap_test();
    id_test();
    check_price_indices<side::buy>();
    check_price_indices<side::sell>();
}
