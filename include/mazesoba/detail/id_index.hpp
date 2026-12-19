#pragma once

#include <mazesoba/detail/pool.hpp>
#include <mazesoba/types.hpp>

#include <algorithm>
#include <bit>

namespace mazesoba::detail {

inline void prefetch_read([[maybe_unused]] const void* address) noexcept {
#if defined(__GNUC__) || defined(__clang__)
    __builtin_prefetch(address, 0, 3);
#endif
}

// Linear probing with backward-shift deletion. Each bucket stores the low
// hash bits to skip unrelated order nodes on misses and during deletion.
// Hits always check the complete ID, including in case of a hash collision.
class id_index {
    struct entry {
        std::uint32_t hash{};
        index slot{none};
    };

public:
    struct location {
        std::size_t bucket;
        index slot;
        std::uint32_t hash;
    };

    id_index(index capacity, std::pmr::memory_resource* resource)
        : slots_(std::bit_ceil(std::size_t{capacity} * 2), entry{}, resource),
          mask_(slots_.size() - 1) {}

    void prefetch(order_id id) const noexcept { prefetch_read(&slots_[mix(id) & mask_]); }

    [[nodiscard]] location lookup(order_id id, const auto& orders) const noexcept {
        const auto hash = mix(id);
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

    void insert(location where, index slot) noexcept {
        assert(slots_[where.bucket].slot == none && slot != none);
        slots_[where.bucket] = {where.hash, slot};
    }

    void erase(std::size_t hole, const auto& orders) noexcept {
        assert(slots_[hole].slot != none);
        for (auto next = (hole + 1) & mask_; slots_[next].slot != none; next = (next + 1) & mask_) {
            const auto e = slots_[next];
            // Only tables larger than 2^32 buckets need another hash bit.
            const auto start = mask_ > none ? mix(orders[e.slot].id) : e.hash;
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
    static std::uint64_t mix(order_id id) noexcept {
        auto x = id.value;
        x ^= x >> 32;
        x += x << 11;
        x ^= x >> 15;
        x += x << 7;
        x ^= x >> 12;
        x ^= x >> 5;
        return x;
    }

    std::pmr::vector<entry> slots_;
    std::size_t mask_;
};

} // namespace mazesoba::detail
