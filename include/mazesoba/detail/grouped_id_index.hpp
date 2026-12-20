#pragma once

#include <mazesoba/detail/id_index.hpp>

#include <cstring>
#include <exception>

#if defined(__SSE2__)
#include <emmintrin.h>
#elif defined(__aarch64__) && defined(__ARM_NEON)
#include <arm_neon.h>
#endif

namespace mazesoba::detail {

// Hints fit in the three bytes after the side in a resting order. Only
// grouped deletion keeps the locations of all surviving entries stable.
template <maker_lookup>
struct maker_hint {};

template <>
struct maker_hint<maker_lookup::home_lane> {
    static constexpr std::uint8_t unknown = 0xff;
    std::uint8_t lane;
};

template <>
struct maker_hint<maker_lookup::bucket> {
    static constexpr std::size_t max_groups = 1U << 20;
    std::uint8_t low, middle, high;

    [[nodiscard]] constexpr std::size_t value() const noexcept {
        return low | (std::size_t{middle} << 8) | (std::size_t{high} << 16);
    }
};

// An empty lane has tag zero. A displaced entry has the high bit set.
// A group counts live entries whose search path continues past it.
// This lets an erase leave a hole without moving any other entry.
template <bool UseSimd = true>
class grouped_id_index {
    static constexpr unsigned lanes = 12;
    static constexpr std::uint8_t displaced = 0x80;
    static constexpr auto no_bucket = std::numeric_limits<std::size_t>::max();

    struct alignas(64) group {
        std::uint8_t tags[lanes]{};
        std::uint32_t overflow{};
        index slots[lanes]{};

        // The first 16 bytes also contain the counter. Mask out those
        // four bytes before interpreting a match as a candidate slot.
        [[nodiscard]] unsigned matches(std::uint8_t tag) const noexcept {
            if constexpr (UseSimd) {
#if defined(__SSE2__)
                __m128i bytes;
                std::memcpy(&bytes, this, sizeof(bytes));
                const auto hits = _mm_cmpeq_epi8(bytes, _mm_set1_epi8(static_cast<char>(tag)));
                return static_cast<unsigned>(_mm_movemask_epi8(hits)) & ((1U << lanes) - 1);
#elif defined(__aarch64__) && defined(__ARM_NEON)
                uint8x16_t bytes;
                std::memcpy(&bytes, this, sizeof(bytes));
                const uint8x16_t weights{1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 0, 0, 0, 0};
                const auto hits = vandq_u8(vceqq_u8(bytes, vdupq_n_u8(tag)), weights);
                return vaddv_u8(vget_low_u8(hits)) | (unsigned{vaddv_u8(vget_high_u8(hits))} << 8);
#endif
            }
            unsigned mask = 0;
            for (unsigned i = 0; i < lanes; ++i) {
                mask |= static_cast<unsigned>(tags[i] == tag) << i;
            }
            return mask;
        }
    };
    static_assert(sizeof(group) == 64 && offsetof(group, slots) == 16);

    static std::uint8_t fingerprint(std::uint32_t hash) noexcept {
        // Mix independently of the low bits used to select a group.
        return static_cast<std::uint8_t>(std::max(1U, (hash * 0x9e3779b9U) >> 25));
    }

    // Four low bits identify the lane. The group index can require 30 bits.
    static std::size_t bucket(std::size_t pos, unsigned lane) noexcept { return (pos << 4) | lane; }

public:
    static constexpr std::size_t group_count(index capacity) noexcept {
        return std::bit_ceil((std::size_t{capacity} * 2 + lanes - 1) / lanes);
    }

    grouped_id_index(index capacity, std::pmr::memory_resource* resource)
        : groups_(group_count(capacity), resource), mask_(groups_.size() - 1) {}

    void prefetch(order_id id) const noexcept { prefetch_hash(mix_id(id)); }
    void prefetch_hash(std::uint64_t hash) const noexcept { prefetch_read(&groups_[hash & mask_]); }

    // Only for hints. A matching tag names a live slot, possibly for a
    // different ID. Ignore displaced entries and never follow overflow.
    [[nodiscard]] index home_candidate(std::uint64_t hash) const noexcept {
        const auto& home = groups_[hash & mask_];
        const auto hits = home.matches(fingerprint(static_cast<std::uint32_t>(hash)));
        return hits ? home.slots[std::countr_zero(hits)] : none;
    }

    [[nodiscard]] id_location lookup(order_id id, const auto& orders) const noexcept {
        return lookup_hashed(id, orders, mix_id(id));
    }

    [[nodiscard]] id_location lookup_hashed(order_id id, const auto& orders,
                                            std::uint64_t mixed) const noexcept {
        const auto hash = static_cast<std::uint32_t>(mixed);
        const auto home = hash & mask_;
        auto pos = home;
        auto tag = fingerprint(hash);
        auto first = no_bucket;
        do {
            const auto& g = groups_[pos];
            for (auto hits = g.matches(tag); hits; hits &= hits - 1) {
                const auto lane = static_cast<unsigned>(std::countr_zero(hits));
                const auto slot = g.slots[lane];
                if (orders[slot].id == id) {
                    return {bucket(pos, lane), slot, hash};
                }
            }
            // A vacancy can precede a displaced duplicate. Remember it
            // while continuing to check all reachable groups.
            if (first == no_bucket) {
                if (const auto free = g.matches(0)) {
                    first = bucket(pos, static_cast<unsigned>(std::countr_zero(free)));
                }
            }
            if (!g.overflow && first != no_bucket) {
                break;
            }
            pos = (pos + 1) & mask_;
            tag |= displaced;
        } while (pos != home);
        assert(first != no_bucket);
        return {first, none, hash};
    }

    template <maker_lookup Mode>
    [[nodiscard]] maker_hint<Mode> hint(id_location where) const noexcept {
        if constexpr (Mode == maker_lookup::bucket) {
            // A larger table ignores the hint and probes by slot.
            return {static_cast<std::uint8_t>(where.bucket),
                    static_cast<std::uint8_t>(where.bucket >> 8),
                    static_cast<std::uint8_t>(where.bucket >> 16)};
        } else if constexpr (Mode == maker_lookup::home_lane) {
            return {(where.hash & mask_) == (where.bucket >> 4)
                        ? static_cast<std::uint8_t>(where.bucket & 15)
                        : maker_hint<Mode>::unknown};
        } else {
            return {};
        }
    }

    // Only for a known live maker. Public ID queries must still compare
    // full IDs and check for displaced duplicates beyond the first hole.
    template <maker_lookup Mode>
    [[nodiscard]] std::size_t maker_bucket(index slot, order_id id,
                                           maker_hint<Mode> location) const noexcept {
        if constexpr (Mode == maker_lookup::bucket) {
            if (groups_.size() <= maker_hint<Mode>::max_groups) [[likely]] {
                const auto loc = location.value();
                assert((loc & 15) < lanes && (loc >> 4) <= mask_);
                assert(groups_[loc >> 4].tags[loc & 15] &&
                       groups_[loc >> 4].slots[loc & 15] == slot);
                return loc;
            }
        }
        const auto hash = static_cast<std::uint32_t>(mix_id(id));
        const auto home = hash & mask_;
        if constexpr (Mode == maker_lookup::home_lane) {
            if (location.lane != maker_hint<Mode>::unknown) [[likely]] {
                assert(location.lane < lanes && groups_[home].tags[location.lane] &&
                       groups_[home].slots[location.lane] == slot);
                return bucket(home, location.lane);
            }
        }
        auto tag = fingerprint(hash);
        auto pos = home;
        do {
            const auto& g = groups_[pos];
            for (auto hits = g.matches(tag); hits; hits &= hits - 1) {
                const auto lane = static_cast<unsigned>(std::countr_zero(hits));
                if (g.slots[lane] == slot) {
                    return bucket(pos, lane);
                }
            }
            assert(g.overflow);
            pos = (pos + 1) & mask_;
            tag |= displaced;
        } while (pos != home);
        std::terminate();
    }

    void insert(id_location where, index slot) noexcept {
        const auto pos = where.bucket >> 4;
        const auto lane = where.bucket & 15;
        auto& g = groups_[pos];
        assert(lane < lanes && g.tags[lane] == 0 && slot != none);
        auto tag = fingerprint(where.hash);
        const auto home = where.hash & mask_;
        if (home != pos) [[unlikely]] {
            for (auto i = home; i != pos; i = (i + 1) & mask_) {
                ++groups_[i].overflow;
            }
            tag |= displaced;
        }
        g.slots[lane] = slot;
        g.tags[lane] = tag;
    }

    void erase(std::size_t where, const auto& orders) noexcept {
        const auto pos = where >> 4;
        const auto lane = where & 15;
        auto& g = groups_[pos];
        assert(lane < lanes && g.tags[lane]);
        if (g.tags[lane] & displaced) [[unlikely]] {
            const auto home = mix_id(orders[g.slots[lane]].id) & mask_;
            for (auto i = home; i != pos; i = (i + 1) & mask_) {
                assert(groups_[i].overflow);
                --groups_[i].overflow;
            }
        }
        g.tags[lane] = 0;
    }

    void clear() noexcept { std::fill(groups_.begin(), groups_.end(), group{}); }
    [[nodiscard]] std::size_t bytes() const noexcept { return groups_.capacity() * sizeof(group); }

private:
    std::pmr::vector<group> groups_;
    std::size_t mask_;
};

} // namespace mazesoba::detail
