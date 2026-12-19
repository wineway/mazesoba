#pragma once

#include "workload.hpp"

#include <bit>

namespace bench {

template <class T>
u64 fold(T value) noexcept {
    if constexpr (sizeof(T) > sizeof(u64)) {
        return static_cast<u64>(value) ^ std::rotl(static_cast<u64>(value >> 64), 23);
    }
    return static_cast<u64>(value);
}

struct digest {
    u64 hash = 1;
    u64 fills = 0;
    unsigned live = 0;
    bool failed = false;

    // Repeated price differences can cancel in a rotate-and-XOR checksum.
    // Mix in order, with different positions for maker and taker IDs.
    void record(u64 first, u64 second) noexcept {
        hash = std::rotl(hash ^ first, 23) * 0x9e3779b185ebca87ULL + second;
    }

    void operator()(const auto& fill) noexcept {
        record(fill.maker.value ^ std::rotl(fill.taker.value, 11),
               fold(fill.amount.value) ^ std::rotl(fold(fill.execution_price.value), 29));
        ++fills;
    }

    void consume(const auto& result) noexcept {
        failed |=
            result.code != mazesoba::status::accepted && result.code != mazesoba::status::cancelled;
        record(fold(result.remaining.value) ^ std::rotl(fold(result.filled.value), 29),
               static_cast<u64>(result.code));
    }

    bool operator==(const digest&) const = default;
};

} // namespace bench
