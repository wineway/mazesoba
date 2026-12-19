#pragma once

#include <mazesoba/types.hpp>

#include <algorithm>
#include <array>
#include <bit>
#include <cassert>

#if defined(__AVX512F__) || defined(__AVX2__)
#include <immintrin.h>
#elif defined(__aarch64__) && defined(__ARM_NEON)
#include <arm_neon.h>
#endif

namespace mazesoba::detail {

// Only [0, used) is sorted. A result of used is a valid insertion position.
template <representation Key, std::size_t N>
[[nodiscard]] unsigned scalar_lower_bound(const Key (&keys)[N], unsigned used, Key key) noexcept {
    assert(used <= N);
    unsigned pos = 0;
    if constexpr (std::same_as<Key, std::uint64_t> && N >= 8) {
        // Skip a sorted group by its maximum. In the first qualifying
        // group only the preceding three keys can be smaller.
        for (; pos + 4 <= used; pos += 4) {
            if (keys[pos + 3] >= key) {
                return pos + (keys[pos] < key) + (keys[pos + 1] < key) + (keys[pos + 2] < key);
            }
        }
    }
    while (pos < used && keys[pos] < key) {
        ++pos;
    }
    return pos;
}

// Pool construction initializes the entire array, including inactive lanes.
// The last block can overlap the previous one but never leaves the array.
// The book chooses a target at build time. There is no per-node CPU test.
template <bool Simd, representation Key, std::size_t N>
[[nodiscard]] unsigned node_lower_bound(const Key (&keys)[N], unsigned used, Key key) noexcept {
    assert(used <= N);
    if constexpr (Simd && std::same_as<Key, std::uint64_t> && N >= 8 && N < 64) {
        if (used < 8) {
            return scalar_lower_bound(keys, used, key);
        }
#if defined(__AVX512F__)
        using word = std::uint64_t;
        // A stop bit wins over any matches in the stale suffix. OR at the
        // physical offsets counts the shared lanes of the last block once.
        const auto query = _mm512_set1_epi64(std::bit_cast<long long>(key));
        const auto block = [&](unsigned i) -> word {
            return _mm512_cmpge_epu64_mask(_mm512_loadu_si512(keys + i), query);
        };
        word mask = word{1} << used;
        for (unsigned i = 0; i < N - 8; i += 8) {
            mask |= block(i) << i;
        }
        mask |= block(N - 8) << (N - 8);
        return static_cast<unsigned>(std::countr_zero(mask));
#elif defined(__AVX2__)
        using word = std::uint64_t;
        // Signed comparisons preserve unsigned order after flipping both
        // sign bits. Pack two groups of four comparisons into one movemask.
        const auto bias = _mm256_set1_epi64x(std::numeric_limits<long long>::min());
        const auto query =
            _mm256_xor_si256(_mm256_set1_epi64x(std::bit_cast<long long>(key)), bias);
        const auto less = [&](unsigned i) {
            const auto x = _mm256_loadu_si256(reinterpret_cast<const __m256i_u*>(keys + i));
            return _mm256_cmpgt_epi64(query, _mm256_xor_si256(x, bias));
        };
        // Bits represent lanes 0,4,1,5,2,6,3,7. Assign each key to exactly
        // one bit, even when the final two blocks overlap.
        static constexpr auto live = [] {
            std::array<word, N + 1> masks{};
            for (unsigned i = 0; i < N; ++i) {
                const unsigned base = (i / 8) * 8;
                const unsigned lane = i - std::min(base, unsigned(N - 8));
                const unsigned bit = base + 2 * (lane % 4) + lane / 4;
                masks[i + 1] = masks[i] | (word{1} << bit);
            }
            return masks;
        }();
        word mask = 0;
        for (unsigned i = 0; i < N; i += 8) {
            const auto start = std::min(i, unsigned(N - 8));
            const auto bits = _mm256_blend_epi32(less(start), less(start + 4), 0xaa);
            mask |= static_cast<word>(_mm256_movemask_ps(_mm256_castsi256_ps(bits))) << i;
        }
        return static_cast<unsigned>(std::popcount(mask & live[used]));
#elif defined(__aarch64__) && defined(__ARM_NEON)
        // Each true lane is all ones. Subtract to count live keys < key.
        const auto query = vdupq_n_u64(key);
        uint64x2_t a{}, b{};
        unsigned i = 0;
        for (; i + 4 <= used; i += 4) {
            a = vsubq_u64(a, vcltq_u64(vld1q_u64(keys + i), query));
            b = vsubq_u64(b, vcltq_u64(vld1q_u64(keys + i + 2), query));
        }
        auto count = static_cast<unsigned>(vaddvq_u64(vaddq_u64(a, b)));
        for (; i < used; ++i) {
            count += keys[i] < key;
        }
        return count;
#endif
    }
    return scalar_lower_bound(keys, used, key);
}

} // namespace mazesoba::detail
