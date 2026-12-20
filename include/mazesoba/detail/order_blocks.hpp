#pragma once

#include <mazesoba/detail/bitmap.hpp>

#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <memory_resource>
#include <utility>
#include <vector>

namespace mazesoba::detail {

// Extra lanes let a price start a new block during turnover. Keep the full
// range of logical capacities when the physical budget reaches the slot limit.
[[nodiscard]] constexpr index default_shared_slots(index max_orders) noexcept {
    const auto slots = (std::size_t{max_orders} * 5 + 1) / 2;
    return static_cast<index>(std::min<std::size_t>(slots, none));
}

// A price level's FIFO tail identifies its current block. Older orders keep
// their slot numbers even if an earlier hole is used for a later arrival.
template <class Order, bool Shared>
class order_blocks {
public:
    static constexpr index width = 8;

private:
    struct alignas(64) block {
        Order orders[width];
    };

public:
    order_blocks(index capacity, std::pmr::memory_resource* resource)
        : blocks_(Shared ? (std::size_t{capacity} + width - 1) / width : capacity, resource),
          free_(blocks_.size(), resource),
          partial_(Shared ? static_cast<index>(blocks_.size()) : 0, resource), capacity_(capacity) {
        assert(Shared || capacity <= none / width);
    }

    [[nodiscard]] index acquire(index tail) noexcept {
        assert(count_ < capacity_ && (tail == none || tail / width < unused_));
        ++count_;
        if constexpr (Shared) {
            if (vacancy_ != none) {
                return std::exchange(vacancy_, none);
            }
        }
        if (tail != none && free_[tail / width]) {
            return take(tail / width);
        }

        // Start a new block for this price whenever possible. Under pressure,
        // any vacant lane is usable, even with one order per distinct price.
        index id;
        if (empty_ != none) {
            id = empty_;
            empty_ = blocks_[id].orders[0].next;
        } else {
            if constexpr (Shared) {
                if (unused_ == blocks_.size()) {
                    return take(partial_.best<false>());
                }
            }
            // In exclusive mode each nonempty block contains at least one
            // live order, so capacity blocks suffice for every distribution.
            assert(unused_ < blocks_.size());
            id = unused_++;
        }
        free_[id] = static_cast<std::uint8_t>(valid(id) - 1);
        if constexpr (Shared) {
            if (free_[id]) {
                partial_.set(id);
            }
        }
        return id * width;
    }

    void release(index slot) noexcept {
        assert(slot / width < unused_ && count_);
        --count_;
        if constexpr (Shared) {
            // After removing one order from a full pool, the next insertion
            // has exactly one choice. Defer opening that block unless a
            // second removal makes the choice meaningful.
            if (count_ == capacity_ - 1) {
                vacancy_ = slot;
                return;
            }
            if (vacancy_ != none) {
                release_lane(std::exchange(vacancy_, none));
            }
        }
        release_lane(slot);
    }

    void clear() noexcept {
        count_ = unused_ = 0;
        empty_ = vacancy_ = none;
        partial_.clear();
    }

    Order& operator[](index slot) noexcept { return blocks_[slot / width].orders[slot % width]; }
    const Order& operator[](index slot) const noexcept {
        return blocks_[slot / width].orders[slot % width];
    }
    [[nodiscard]] index size() const noexcept { return count_; }
    [[nodiscard]] index capacity() const noexcept { return capacity_; }
    [[nodiscard]] std::size_t bytes() const noexcept {
        return blocks_.capacity() * sizeof(block) + free_.capacity() + partial_.bytes();
    }

private:
    void release_lane(index slot) noexcept {
        const auto id = slot / width;
        const auto bit = 1U << (slot % width);
        const auto before = free_[id];
        assert(!(before & bit));
        free_[id] = static_cast<std::uint8_t>(before | bit);
        if (free_[id] == valid(id)) {
            if constexpr (Shared) {
                if (before) {
                    partial_.reset(id);
                }
            }
            blocks_[id].orders[0].next = empty_;
            empty_ = id;
        } else if constexpr (Shared) {
            if (!before) {
                partial_.set(id);
            }
        }
    }

    // A short last block must never hand out padding or the sentinel slot.
    std::uint8_t valid(index id) const noexcept {
        if constexpr (!Shared) {
            return 0xff;
        }
        return static_cast<std::uint8_t>((1U << std::min(width, capacity_ - id * width)) - 1);
    }

    index take(index id) noexcept {
        assert(id < unused_ && free_[id]);
        auto& mask = free_[id];
        const auto lane = static_cast<index>(std::countr_zero(mask));
        mask = static_cast<std::uint8_t>(mask & (mask - 1));
        if constexpr (Shared) {
            if (!mask) {
                partial_.reset(id);
            }
        }
        return id * width + lane;
    }

    std::pmr::vector<block> blocks_;
    std::pmr::vector<std::uint8_t> free_;
    bitmap partial_;
    index capacity_;
    index count_{};
    index unused_{};
    index empty_{none};
    index vacancy_{none};
};

} // namespace mazesoba::detail
