#pragma once

#include <cassert>
#include <cstdint>
#include <limits>
#include <memory_resource>
#include <vector>

namespace mazesoba::detail {

using index = std::uint32_t;
inline constexpr index none = std::numeric_limits<index>::max();
static_assert(sizeof(std::size_t) >= 8);

// Free slots reuse an existing link in T. Clear discards the high-water
// mark in O(1). Callers initialize every live field on acquire.
template <class T, index T::* Link>
class pool {
public:
    pool(std::size_t capacity, std::pmr::memory_resource* resource) : data_(capacity, resource) {
        assert(capacity <= none);
    }

    [[nodiscard]] index acquire() noexcept {
        assert(count_ < data_.size());
        ++count_;
        if (free_ == none) {
            return unused_++;
        }
        const auto slot = free_;
        free_ = data_[slot].*Link;
        return slot;
    }

    void release(index slot) noexcept {
        assert(slot < unused_ && count_ != 0);
        data_[slot].*Link = free_;
        free_ = slot;
        --count_;
    }

    void clear() noexcept {
        free_ = none;
        unused_ = count_ = 0;
    }

    T& operator[](index slot) noexcept { return data_[slot]; }
    const T& operator[](index slot) const noexcept { return data_[slot]; }
    [[nodiscard]] index size() const noexcept { return count_; }
    [[nodiscard]] index capacity() const noexcept { return static_cast<index>(data_.size()); }
    [[nodiscard]] std::size_t bytes() const noexcept { return data_.capacity() * sizeof(T); }

private:
    std::pmr::vector<T> data_;
    index free_{none};
    index unused_{};
    index count_{};
};

} // namespace mazesoba::detail
