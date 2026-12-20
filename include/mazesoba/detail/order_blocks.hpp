#pragma once

#include <mazesoba/detail/bitmap.hpp>

#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <limits>
#include <memory_resource>
#include <new>
#include <utility>
#include <vector>

namespace mazesoba::detail {

// Extra lanes let a price start a new block during turnover. Keep the full
// range of logical capacities when the physical budget reaches the slot limit.
[[nodiscard]] constexpr index default_shared_slots(index max_orders) noexcept {
    const auto slots = (std::size_t{max_orders} * 5 + 1) / 2;
    return static_cast<index>(std::min<std::size_t>(slots, none));
}

// A single array lets ID lookups and FIFO walks index by slot directly.
// Align its base without imposing cache-line padding on individual orders.
template <class T>
struct order_allocator {
    using value_type = T;
    static constexpr auto alignment = std::max<std::size_t>(64, alignof(T));
    std::pmr::memory_resource* resource;

    explicit order_allocator(std::pmr::memory_resource* r) noexcept : resource(r) {}
    template <class U>
    order_allocator(const order_allocator<U>& other) noexcept : resource(other.resource) {}

    [[nodiscard]] T* allocate(std::size_t n) {
        if (n > std::numeric_limits<std::size_t>::max() / sizeof(T)) {
            throw std::bad_array_new_length();
        }
        return static_cast<T*>(resource->allocate(n * sizeof(T), alignment));
    }
    void deallocate(T* p, std::size_t n) noexcept {
        resource->deallocate(p, n * sizeof(T), alignment);
    }
    template <class U>
    bool operator==(const order_allocator<U>& other) const noexcept {
        return resource == other.resource;
    }
};

// A price level's FIFO tail identifies its current block. Older orders keep
// their slot numbers even if an earlier hole is used for a later arrival.
template <class Order, bool Shared>
class order_blocks {
public:
    static constexpr index width = 8;
    static_assert(width * sizeof(Order) % 64 == 0);

private:
    // Rounding UINT32_MAX slots up to a whole block needs 33 bits.
    static constexpr std::size_t block_count(std::size_t capacity) noexcept {
        return Shared ? (capacity + width - 1) / width : capacity;
    }

public:
    order_blocks(index capacity, std::pmr::memory_resource* resource)
        : orders_(block_count(capacity) * width, order_allocator<Order>{resource}),
          free_(block_count(capacity), resource),
          partial_(Shared ? static_cast<index>(free_.size()) : 0, resource), capacity_(capacity),
          short_mask_(static_cast<std::uint8_t>((1U << (capacity % width)) - 1)) {
        assert(Shared || capacity <= none / width);
    }

    [[nodiscard]] index acquire(index tail) noexcept {
        assert(count_ < capacity_ && (tail == none || tail / width < unused_));
        ++count_;
        // A deferred vacancy still looks occupied in the masks. If any
        // lane is free in the tail block, no reservation can exist.
        if (tail != none) {
            const auto id = tail / width;
            if (const auto before = free_[id]) {
                return take(id, before);
            }
        }
        if constexpr (Shared) {
            if (vacancy_ != none) {
                return std::exchange(vacancy_, none);
            }
        }

        // Start a new block for this price whenever possible. Under pressure,
        // any vacant lane is usable, even with one order per distinct price.
        index id;
        if (empty_ != none) {
            id = empty_;
            empty_ = orders_[id * width].next;
        } else {
            if constexpr (Shared) {
                if (unused_ == free_.size()) {
                    id = partial_.best<false>();
                    assert(id != none);
                    return take(id, free_[id]);
                }
            }
            // In exclusive mode each nonempty block contains at least one
            // live order, so capacity blocks suffice for every distribution.
            assert(unused_ < free_.size());
            id = unused_++;
        }
        const auto mask = static_cast<std::uint8_t>(valid(id) - 1);
        free_[id] = mask;
        if constexpr (Shared) {
            if (mask) {
                partial_.set(id);
            }
        }
        return id * width;
    }

    void release(index slot) noexcept {
        assert(slot / width < unused_ && count_);
        --count_;
        if constexpr (Shared) {
            // Only the first two removals from a physically full pool can
            // create or flush a deferred vacancy. Flush the older one first
            // since both slots may belong to the same block.
            const auto room = capacity_ - count_;
            if (room <= 2) [[unlikely]] {
                if (room == 1) {
                    vacancy_ = slot;
                    return;
                }
                if (vacancy_ != none) {
                    release_lane(std::exchange(vacancy_, none));
                }
            }
        }
        release_lane(slot);
    }

    void clear() noexcept {
        count_ = unused_ = 0;
        empty_ = vacancy_ = none;
        partial_.clear();
    }

    Order& operator[](index slot) noexcept { return orders_[slot]; }
    const Order& operator[](index slot) const noexcept { return orders_[slot]; }
    [[nodiscard]] index size() const noexcept { return count_; }
    [[nodiscard]] index capacity() const noexcept { return capacity_; }
    [[nodiscard]] std::size_t bytes() const noexcept {
        return orders_.capacity() * sizeof(Order) + free_.capacity() + partial_.bytes();
    }

private:
    void release_lane(index slot) noexcept {
        const auto id = slot / width;
        const auto bit = 1U << (slot % width);
        const auto before = free_[id];
        assert(!(before & bit));
        const auto after = static_cast<std::uint8_t>(before | bit);
        free_[id] = after;
        if (after == valid(id)) {
            if constexpr (Shared) {
                if (before) {
                    partial_.reset(id);
                }
            }
            orders_[id * width].next = empty_;
            empty_ = id;
        } else if constexpr (Shared) {
            if (!before) {
                partial_.set(id);
            }
        }
    }

    // For whole blocks capacity_ / width is one past the last block.
    // A short final block's mask excludes padding and the sentinel slot.
    std::uint8_t valid(index id) const noexcept {
        if constexpr (!Shared) {
            return 0xff;
        }
        return id == capacity_ / width ? short_mask_ : 0xff;
    }

    index take(index id, std::uint8_t before) noexcept {
        assert(id < unused_ && before && free_[id] == before);
        const auto lane = static_cast<index>(std::countr_zero(before));
        const auto mask = static_cast<std::uint8_t>(before & (before - 1));
        free_[id] = mask;
        if constexpr (Shared) {
            if (!mask) {
                partial_.reset(id);
            }
        }
        return id * width + lane;
    }

    std::vector<Order, order_allocator<Order>> orders_;
    std::pmr::vector<std::uint8_t> free_;
    bitmap partial_;
    index capacity_;
    std::uint8_t short_mask_;
    index count_{};
    index unused_{};
    index empty_{none};
    index vacancy_{none};
};

} // namespace mazesoba::detail
