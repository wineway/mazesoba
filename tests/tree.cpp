#include "check.hpp"
#include <mazesoba/detail/bplus_tree.hpp>
#include <mazesoba/detail/btree.hpp>

#include <array>
#include <numeric>
#include <random>

using namespace mazesoba;

template <class Key, class Tree>
void exercise_tree() {
    constexpr std::uint32_t count = 16384;
    typename Tree::arena nodes(Tree::node_capacity(count, 4), std::pmr::new_delete_resource());
    std::array<Tree, 4> trees;
    std::vector<std::uint32_t> keys(count);
    std::iota(keys.begin(), keys.end(), 0U);
    std::mt19937 rng(1281);
    auto price = [](std::uint32_t i) -> Key {
        if constexpr (sizeof(Key) > 8) {
            return (Key{i} << 70) | i;
        }
        return i;
    };
    std::vector<bool> present(count);
    auto check = [&](auto& t, unsigned tree_id, unsigned mask) {
        std::vector<std::uint32_t> ascending, descending;
        t.template visit<false>(nodes, [&](auto slot) { ascending.push_back(slot); });
        t.template visit<true>(nodes, [&](auto slot) { descending.push_back(slot); });
        std::reverse(descending.begin(), descending.end());
        CHECK(ascending == descending);
        CHECK(t.empty() == ascending.empty());
        CHECK(t.template best<false>(nodes) ==
              (ascending.empty() ? detail::none : ascending.front()));
        CHECK(t.template best<true>(nodes) ==
              (ascending.empty() ? detail::none : ascending.back()));
        std::size_t j = 0;
        for (std::uint32_t i = 0; i < count; ++i) {
            if ((i & mask) != tree_id) {
                continue;
            }
            CHECK(t.find(nodes, price(i)) == (present[i] ? i : detail::none));
            if (present[i]) {
                CHECK(j < ascending.size() && ascending[j++] == i);
            }
        }
        CHECK(j == ascending.size());
    };

    for (unsigned round = 0; round < 8; ++round) {
        const unsigned mask = round < 4 ? 0 : 3;
        if (round % 4 == 1) {
            std::reverse(keys.begin(), keys.end());
        } else if (round % 4 >= 2) {
            std::shuffle(keys.begin(), keys.end(), rng);
        }
        for (auto key : keys) {
            auto& t = trees[key & mask];
            CHECK(t.find(nodes, price(key)) == detail::none);
            CHECK(t.get_or_insert(nodes, price(key), [key] { return key; }) == key);
            CHECK(t.get_or_insert(nodes, price(key), [] { return detail::none; }) == key);
            present[key] = true;
        }
        for (unsigned i = 0; i <= mask; ++i) {
            check(trees[i], i, mask);
        }
        if (round % 4 == 3) {
            // Toggle random entries while both insertion and deletion can
            // restructure a multi-level tree, then fill it back to capacity.
            for (unsigned j = 0; j < count * 4; ++j) {
                const auto key = static_cast<std::uint32_t>(rng() % count);
                auto& t = trees[key & mask];
                if (present[key]) {
                    t.erase(nodes, price(key));
                } else {
                    CHECK(t.get_or_insert(nodes, price(key), [key] { return key; }) == key);
                }
                present[key] = !present[key];
                if (j % count == 0) {
                    for (unsigned i = 0; i <= mask; ++i) {
                        check(trees[i], i, mask);
                    }
                }
            }
            for (auto key : keys) {
                auto& t = trees[key & mask];
                CHECK(t.get_or_insert(nodes, price(key), [key] { return key; }) == key);
                present[key] = true;
            }
        }
        if (round % 4 >= 2) {
            std::shuffle(keys.begin(), keys.end(), rng);
        }
        unsigned remaining = count;
        for (auto key : keys) {
            auto& t = trees[key & mask];
            CHECK(t.find(nodes, price(key)) == key);
            if (round % 4 == 0) {
                CHECK(t.template best<false>(nodes) == key);
                t.template pop_best<false>(nodes);
            } else if (round % 4 == 1) {
                CHECK(t.template best<true>(nodes) == key);
                t.template pop_best<true>(nodes);
            } else {
                t.erase(nodes, price(key));
            }
            present[key] = false;
            CHECK(t.find(nodes, price(key)) == detail::none);
            if (--remaining % 2048 == 0) {
                for (unsigned i = 0; i <= mask; ++i) {
                    check(trees[i], i, mask);
                }
            }
        }
        CHECK(nodes.size() == 0);
        std::iota(keys.begin(), keys.end(), 0U);
    }
}

template <class Key, std::size_t Bytes>
void exercise() {
    exercise_tree<Key, detail::bplus_tree<Key, Bytes>>();
    exercise_tree<Key, detail::btree<Key, Bytes>>();
}

int main() {
    // A 2-3-4 tree forces frequent promotions and empty-child repairs.
    exercise_tree<uint128_t, detail::btree<uint128_t, 128>>();
    exercise<std::uint64_t, 256>();
    exercise<uint128_t, 256>();
    exercise<std::uint64_t, 192>();
    exercise<uint128_t, 192>();
    exercise<std::uint64_t, 512>();
    exercise<uint128_t, 512>();
    exercise<uint128_t, 768>();

    constexpr tree_options both{.simd_search = true, .masked_shifts = true};
    exercise_tree<std::uint64_t, detail::bplus_tree<std::uint64_t, 512, both>>();
    exercise_tree<std::uint64_t, detail::btree<std::uint64_t, 512, both>>();
    constexpr tree_options split{.simd_search = true, .split_prices = true};
    exercise_tree<uint128_t, detail::bplus_tree<uint128_t, 768, split>>();
    exercise_tree<uint128_t, detail::btree<uint128_t, 768, split>>();
    exercise_tree<uint128_t, detail::btree<uint128_t, 128, split>>();
}
