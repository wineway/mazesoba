#pragma once

#include <mazesoba/detail/node_search.hpp>
#include <mazesoba/detail/node_shift.hpp>

namespace mazesoba::detail {

// Explicit writes and copies keep the two physical layouts interchangeable.
// All lanes are initialized once, including those beyond a node's live prefix.
template <representation Key, std::size_t N, tree_options Options>
class node_keys {
public:
    [[nodiscard]] Key operator[](unsigned i) const noexcept { return keys_[i]; }
    void set(unsigned i, Key key) noexcept { keys_[i] = key; }

    void copy_from(unsigned dest, const node_keys& source, unsigned first,
                   unsigned count) noexcept {
        std::copy_n(source.keys_ + first, count, keys_ + dest);
    }

    template <bool Right, bool Endpoint = false>
    void shift(index (&slots)[N], unsigned first, unsigned last) noexcept {
        shift_entries<Right, Options.masked_shifts && !Endpoint>(keys_, slots, first, last);
    }

    [[nodiscard]] unsigned lower_bound(unsigned used, Key key) const noexcept {
        return node_lower_bound<Options.simd_search>(keys_, used, key);
    }

private:
    Key keys_[N]{};
};

template <std::size_t N, tree_options Options>
    requires(Options.split_prices)
class alignas(uint128_t) node_keys<uint128_t, N, Options> {
    using word = std::uint64_t;

public:
    [[nodiscard]] uint128_t operator[](unsigned i) const noexcept {
        return (uint128_t{high_[i]} << 64) | low_[i];
    }

    void set(unsigned i, uint128_t key) noexcept {
        high_[i] = static_cast<word>(key >> 64);
        low_[i] = static_cast<word>(key);
    }

    void copy_from(unsigned dest, const node_keys& source, unsigned first,
                   unsigned count) noexcept {
        std::copy_n(source.high_ + first, count, high_ + dest);
        std::copy_n(source.low_ + first, count, low_ + dest);
    }

    template <bool Right, bool Endpoint = false>
    void shift(index (&slots)[N], unsigned first, unsigned last) noexcept {
        assert(first <= last && last < N);
        shift_one<Right>(high_, first, last);
        shift_one<Right>(low_, first, last);
        shift_one<Right>(slots, first, last);
    }

    [[nodiscard]] unsigned lower_bound(unsigned used, uint128_t key) const noexcept {
        assert(used <= N);
        if (!used) {
            return 0;
        }
        const auto hi = static_cast<word>(key >> 64);
        const auto lo = static_cast<word>(key);
        if (high_[0] == high_[used - 1]) {
            // Only a uniform high word makes the whole low column sorted.
            if (hi != high_[0]) {
                return hi < high_[0] ? 0 : used;
            }
            return node_lower_bound<Options.simd_search>(low_, used, lo);
        }
        auto pos = node_lower_bound<Options.simd_search>(high_, used, hi);
        while (pos < used && high_[pos] == hi && low_[pos] < lo) {
            ++pos;
        }
        return pos;
    }

private:
    word high_[N]{}, low_[N]{};
};

} // namespace mazesoba::detail
