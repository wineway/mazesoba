#pragma once

#include <mazesoba/detail/pool.hpp>
#include <mazesoba/types.hpp>

#include <algorithm>
#include <bit>

#if defined(__aarch64__) && defined(__ARM_NEON)
#include <arm_neon.h>
#endif

namespace mazesoba::detail {

struct id_location {
    std::size_t bucket;
    index slot;
    std::uint32_t hash;
};

// The same unsigned operations mix one ID or several independent lanes.
template <class Word>
constexpr Word mix_bits(Word x) noexcept {
    const auto left = [](Word value, int bits) -> Word {
#if defined(__aarch64__) && defined(__ARM_NEON)
        if constexpr (std::same_as<Word, uint64x2_t>) {
            // Clang can otherwise extract both lanes for scalar shifted adds.
            // A broadcast shift count keeps both steps in NEON registers.
            return vshlq_u64(value, vdupq_n_s64(bits));
        }
#endif
        return value << bits;
    };
    x ^= x >> 32;
    x += left(x, 11);
    x ^= x >> 15;
    x += left(x, 7);
    x ^= x >> 12;
    x ^= x >> 5;
    return x;
}

inline constexpr std::uint64_t mix_id(order_id id) noexcept {
    return mix_bits(id.value);
}

#if defined(__GNUC__) || defined(__clang__)
inline constexpr bool prefetch_supported = true;
inline void prefetch_read(const void* address) noexcept {
#ifdef MAZESOBA_TEST_PREFETCH
    MAZESOBA_TEST_PREFETCH(address);
#endif
    __builtin_prefetch(address, 0, 3);
}
#else
inline constexpr bool prefetch_supported = false;
inline void prefetch_read(const void*) noexcept {
}
#endif

// Linear probing with backward-shift deletion. Each bucket stores the low
// hash bits to skip unrelated order nodes on misses and during deletion.
// Hits always check the complete ID, including in case of a hash collision.
class id_index {
    struct entry {
        std::uint32_t hash{};
        index slot{none};
    };

public:
    id_index(index capacity, std::pmr::memory_resource* resource)
        : slots_(std::bit_ceil(std::size_t{capacity} * 2), entry{}, resource),
          mask_(slots_.size() - 1) {}

    void prefetch(order_id id) const noexcept { prefetch_hash(mix_id(id)); }
    void prefetch_hash(std::uint64_t hash) const noexcept { prefetch_read(&slots_[hash & mask_]); }

    [[nodiscard]] id_location lookup(order_id id, const auto& orders) const noexcept {
        return lookup_hashed(id, orders, mix_id(id));
    }

    [[nodiscard]] id_location lookup_hashed(order_id id, const auto& orders,
                                            std::uint64_t hash) const noexcept {
        auto bucket = hash & mask_;
        const auto tag = static_cast<std::uint32_t>(hash);
        for (;;) {
            const auto e = slots_[bucket];
            if (e.slot == none || (e.hash == tag && orders[e.slot].id == id)) {
                return {bucket, e.slot, tag};
            }
            bucket = (bucket + 1) & mask_;
        }
    }

    void insert(id_location where, index slot) noexcept {
        assert(slots_[where.bucket].slot == none && slot != none);
        slots_[where.bucket] = {where.hash, slot};
    }

    void erase(std::size_t hole, const auto& orders) noexcept {
        assert(slots_[hole].slot != none);
        for (auto next = (hole + 1) & mask_; slots_[next].slot != none; next = (next + 1) & mask_) {
            const auto e = slots_[next];
            // Only tables larger than 2^32 buckets need another hash bit.
            const auto start = mask_ > none ? mix_id(orders[e.slot].id) : e.hash;
            // Move iff a lookup from start would hit the hole before next.
            if (((hole - start) & mask_) < ((next - start) & mask_)) {
                slots_[hole] = e;
                hole = next;
            }
        }
        slots_[hole].slot = none;
    }

    void clear() noexcept { std::fill(slots_.begin(), slots_.end(), entry{}); }
    [[nodiscard]] std::size_t bytes() const noexcept { return slots_.capacity() * sizeof(entry); }

private:
    std::pmr::vector<entry> slots_;
    std::size_t mask_;
};

} // namespace mazesoba::detail
