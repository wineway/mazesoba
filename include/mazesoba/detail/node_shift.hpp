#pragma once

#include <mazesoba/detail/pool.hpp>
#include <mazesoba/types.hpp>

#include <algorithm>

#if defined(__AVX512F__)
#include <immintrin.h>
#endif

namespace mazesoba::detail {

#if defined(__AVX512F__)
// Bit i transfers one entry between cells i and i+1. Process blocks in
// memmove order so no store overwrites a source for the following block.
template <bool Right, class T, std::size_t N>
void masked_shift(T (&a)[N], std::uint64_t mask) noexcept {
    static_assert((sizeof(T) == 4 || sizeof(T) == 8) && 2 <= N && N <= 64);
    constexpr unsigned lanes = 64 / sizeof(T);
    constexpr unsigned blocks = (N - 2) / lanes + 1;
    for (unsigned j = 0; j < blocks; ++j) {
        const unsigned i = (Right ? blocks - 1 - j : j) * lanes;
        const auto* source = a + i + !Right;
        auto* target = a + i + Right;
        if constexpr (sizeof(T) == 8) {
            const auto bits = static_cast<__mmask8>(mask >> i);
            _mm512_mask_storeu_epi64(target, bits, _mm512_maskz_loadu_epi64(bits, source));
        } else {
            const auto bits = static_cast<__mmask16>(mask >> i);
            _mm512_mask_storeu_epi32(target, bits, _mm512_maskz_loadu_epi32(bits, source));
        }
    }
}
#endif

template <bool Right, class T, std::size_t N>
void shift_one(T (&a)[N], unsigned first, unsigned last) noexcept {
    if constexpr (Right) {
        std::move_backward(a + first, a + last, a + last + 1);
    } else {
        std::move(a + first + 1, a + last + 1, a + first);
    }
}

// last is the size before insertion or after erasure. The same mask moves
// the price and its slot, even though they have different lane widths.
template <bool Right, bool Masked, representation Key, std::size_t N>
void shift_entries(Key (&keys)[N], index (&slots)[N], unsigned first, unsigned last) noexcept {
    assert(first <= last && last < N);
#if defined(__AVX512F__)
    if constexpr (Masked && sizeof(Key) == 8 && 2 <= N && N <= 64) {
        if (first != last) {
            const auto mask = (std::uint64_t{1} << last) - (std::uint64_t{1} << first);
            masked_shift<Right>(keys, mask);
            masked_shift<Right>(slots, mask);
        }
        return;
    }
#endif
    shift_one<Right>(keys, first, last);
    shift_one<Right>(slots, first, last);
}

} // namespace mazesoba::detail
