#include "check.hpp"
#include <mazesoba/detail/price_index.hpp>

#include <array>
#include <map>
#include <random>

namespace {
using namespace mazesoba;
using u32 = std::uint32_t;
using u64 = std::uint64_t;
using enum side;
template <class Key, tree_kind Kind = tree_kind::bplus>
using circular = detail::price_index<Key, true, Kind, tree_options{}, true>;

template <class Key>
bool inside(Key key, Key start, u32 width) {
    return key >= start && key - start < width;
}

// Compute the first crossing independently, by scanning every live price.
// Reclassify *all* prices at the new bounds to count actual transfers.
template <class Key, class Keys>
window_step_result<Key> predict(Key start, u32 width, Key target, const Keys& keys) {
    if (!width || start == target) {
        return {start, target == start};
    }
    if (target > std::numeric_limits<Key>::max() - (width - 1)) {
        return {start, false, 0, 0, window_error::invalid_target};
    }
    const auto last = start + (width - 1);
    Key next = target;
    for (Key p : keys) {
        if (start < target) {
            if (inside(p, start, width) && p < next) {
                next = p + 1;
            } else if (p > last) {
                next = std::min(next, p - (width - 1));
            }
        } else if (inside(p, start, width) && p >= width) {
            next = std::max(next, p - width);
        } else if (p < start) {
            next = std::max(next, p);
        }
    }
    window_step_result<Key> result{next, next == target};
    for (Key p : keys) {
        const bool before = inside(p, start, width);
        const bool after = inside(p, next, width);
        result.entered += !before && after;
        result.left += before && !after;
    }
    CHECK(result.entered <= 1 && result.left <= 1);
    return result;
}

template <class Key, tree_kind Kind, class Keys>
auto advance(circular<Key, Kind>& prices, Key target, const Keys& keys) {
    const auto old = prices.start();
    const auto width = prices.width();
    const auto head = prices.head();
    const auto expected = predict(old, width, target, keys);
    const auto step = prices.step_toward(target, [&](u32 slot) {
        CHECK(slot < keys.size());
        return keys[slot];
    });
    CHECK(expected == step);
    CHECK(prices.start() == step.start && width == prices.width());
    const auto distance = std::max(old, step.start) - std::min(old, step.start);
    if (width && distance <= width) {
        const auto d = static_cast<u64>(distance);
        CHECK(prices.head() == (head + (old < step.start ? d : width - d)) % width);
    } else {
        CHECK(prices.head() == 0);
    }
    return step;
}

template <side Side, class Index, class Keys>
void check_side(Index& prices, const Keys& keys, u32 bids) {
    const auto count = Side == buy ? bids : keys.size() - bids;
    const auto id = [&](u32 i) {
        return Side == buy ? bids - 1 - i : bids + i;
    };
    CHECK(prices.template best<Side>() == (count ? id(0) : detail::none));
    u32 visited = 0;
    prices.template visit<Side>([&](u32 slot) {
        CHECK(visited < count && slot == id(visited));
        ++visited;
    });
    CHECK(visited == count);
    for (u32 i = 0; i < count; ++i) {
        const auto found = prices.template get_or_insert<Side>(keys[id(i)], [] {
            CHECK(false);
            return detail::none;
        });
        CHECK(found == id(i));
    }
}

template <class Index, class Keys>
void populate(Index& prices, const Keys& keys, u32 bids) {
    for (u32 i = 0; i < keys.size(); ++i) {
        auto make = [i] {
            return i;
        };
        CHECK((i < bids ? prices.template get_or_insert<buy>(keys[i], make)
                        : prices.template get_or_insert<sell>(keys[i], make)) == i);
    }
}

// Same finite domain as docs/sliding-window-check.py. An empty reverse
// movement makes every physical head reachable without a test-only setter.
void exhaustive() {
    u32 cases = 0, both = 0, jumps = 0;
    std::vector<u64> keys;
    for (u32 mask = 0; mask < 256; ++mask) {
        keys.clear();
        for (unsigned i = 0; i < 8; ++i) {
            if (mask & (1U << i)) {
                keys.push_back(i + 1);
            }
        }
        for (u32 split = 0; split <= keys.size(); ++split) {
            for (u32 width = 1; width <= 9; ++width) {
                for (u64 start = 0; start + width <= 9; ++start) {
                    for (u32 head = 0; head < width; ++head) {
                        for (u64 target = 0; target + width <= 9; ++target) {
                            circular<u64> prices(8, start + width - head, width,
                                                 std::pmr::get_default_resource());
                            CHECK(prices.step_toward(start, [](u32) { return u64{}; }).reached);
                            CHECK(prices.head() == head);
                            populate(prices, keys, split);
                            const auto moved = advance(prices, target, keys);
                            check_side<buy>(prices, keys, split);
                            check_side<sell>(prices, keys, split);
                            ++cases;
                            both += moved.entered && moved.left;
                            jumps +=
                                std::max(start, moved.start) - std::min(start, moved.start) > width;
                        }
                    }
                }
            }
        }
    }
    CHECK(cases == 1'056'000 && both == 230'927 && jumps == 20'508);
}

template <class Key, tree_kind Kind>
void boundaries() {
    constexpr Key max = std::numeric_limits<Key>::max();
    constexpr Key high = sizeof(Key) == 16 ? static_cast<Key>(uint128_t{1} << 64) : max / 2 + 1;
    for (u32 w : {0U, 1U, 2U, 63U, 64U, 65U, 201U, 4095U, 4096U, 4097U, 8192U}) {
        circular<Key, Kind> prices(100, 0, w, std::pmr::get_default_resource());
        std::vector<Key> keys{1, 2, high - 1, high, high + 1, max - 1, max};
        for (Key i : {Key{63}, Key{64}, Key{4096}, Key{w}}) {
            if (i) {
                keys.insert(keys.end(), {i, max - i, high - i, high + i});
            }
        }
        std::ranges::sort(keys);
        keys.erase(std::unique(keys.begin(), keys.end()), keys.end());
        const auto split = static_cast<u32>(std::ranges::lower_bound(keys, high) - keys.begin());
        populate(prices, keys, split);
        for (const Key target :
             {max, Key{0}, max - (w ? w - 1 : 0), high - 1, high + 1, high - w, high, Key{0}}) {
            for (unsigned i = 0;; ++i) {
                CHECK(i <= 2 * keys.size());
                const auto moved = advance(prices, target, keys);
                check_side<buy>(prices, keys, split);
                check_side<sell>(prices, keys, split);
                if (!w || moved.reached || moved.error != window_error::none) {
                    break;
                }
            }
        }
        for (u32 i = split; i > 0; --i) {
            CHECK(prices.template pop_best<buy>(keys[i - 1]) == (i > 1 ? i - 2 : detail::none));
        }
        for (u32 i = split; i < keys.size(); ++i) {
            CHECK(prices.template pop_best<sell>(keys[i]) ==
                  (i + 1 < keys.size() ? i + 1 : detail::none));
        }
    }
}

template <side Side, tree_kind Kind>
void tree_repairs() {
    // Fill an entire arena's logical capacity with individual levels.
    // Empty the source tree through its endpoint, then rebuild it.
    constexpr u32 count = 4097;
    circular<u64, Kind> prices(count, 0, count, std::pmr::get_default_resource());
    auto* pool = std::pmr::get_default_resource();
    CHECK(prices.tree_bytes() == circular<u64, Kind>(count, 0, 1, pool).tree_bytes());
    std::map<u64, u32> expected;
    for (u32 i = 0; i < count; ++i) {
        const auto p = 50'000 + i;
        CHECK(prices.template get_or_insert<Side>(p, [i] { return i; }) == i);
        expected.emplace(p, i);
    }
    const auto check = [&]() {
        auto it = expected.begin();
        auto rev = expected.rbegin();
        prices.template visit<Side>([&](u32 id) {
            if constexpr (Side == buy) {
                CHECK(rev != expected.rend() && (rev++)->second == id);
            } else {
                CHECK(it != expected.end() && (it++)->second == id);
            }
        });
        CHECK(Side == buy ? rev == expected.rend() : it == expected.end());
        CHECK(prices.template best<Side>() ==
              (Side == buy ? expected.rbegin()->second : expected.begin()->second));
    };
    for (u64 goal : {60'000U, 0U, 50'000U}) {
        for (unsigned i = 0;; ++i) {
            CHECK(i <= 2 * count);
            const auto step = prices.step_toward(goal, [](u32 slot) { return u64{50000} + slot; });
            if (i % 127 == 0 || step.reached) {
                check();
            }
            if (step.reached) {
                break;
            }
        }
    }
    for (u32 i = 0; i < count; ++i) {
        const u64 p = 50000 + (i * 211U) % count;
        prices.template erase<Side>(p);
        expected.erase(p);
        if (i % 71 == 0 && !expected.empty()) {
            check();
        }
    }
    CHECK(expected.empty() && prices.template best<Side>() == detail::none);
}
} // namespace

int main() {
    exhaustive();
    boundaries<u64, tree_kind::bplus>();
    boundaries<uint128_t, tree_kind::bplus>();
    boundaries<u64, tree_kind::btree>();
    boundaries<uint128_t, tree_kind::btree>();
    tree_repairs<buy, tree_kind::bplus>();
    tree_repairs<sell, tree_kind::bplus>();
    tree_repairs<buy, tree_kind::btree>();
    tree_repairs<sell, tree_kind::btree>();
}
