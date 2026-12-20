#pragma once

#include <mazesoba/detail/id_index.hpp>

#include <array>
#include <cstring>
#include <span>

namespace mazesoba::detail {

using hash_block = std::array<std::uint64_t, 8>;

constexpr bool is_staged(prefetch_schedule schedule) noexcept {
    return schedule == prefetch_schedule::two_stage || schedule == prefetch_schedule::three_stage;
}

// GCC and Clang vector types let the scalar hash specify all shifts and
// wraparound additions once. Select a native lane count at compile time.
#if defined(__GNUC__) && defined(__AVX512F__)
using hash_pack [[gnu::vector_size(64)]] = std::uint64_t;
#elif defined(__GNUC__) && defined(__AVX2__)
using hash_pack [[gnu::vector_size(32)]] = std::uint64_t;
#elif defined(__aarch64__) && defined(__ARM_NEON)
using hash_pack = uint64x2_t;
#else
using hash_pack = std::uint64_t;
#endif

template <hash_mode Mode, class Command, class Pack = hash_pack>
void prepare_hashes(std::span<const Command> commands, hash_block& hashes) noexcept {
    assert(commands.size() <= hashes.size());
    const auto id_at = [&](std::size_t i) {
        return std::visit([](const auto& order) { return order.id; }, commands[i]);
    };
    if constexpr (Mode == hash_mode::simd && sizeof(Pack) > sizeof(std::uint64_t)) {
        if (commands.size() == hashes.size()) {
            constexpr auto lanes = sizeof(Pack) / sizeof(std::uint64_t);
            for (std::size_t i = 0; i < hashes.size(); i += lanes) {
                Pack ids{};
                for (std::size_t j = 0; j < lanes; ++j) {
                    ids[j] = id_at(i + j).value;
                }
                const auto mixed = mix_bits(ids);
                std::memcpy(hashes.data() + i, &mixed, sizeof(mixed));
            }
            return;
        }
    }
    for (std::size_t i = 0; i < commands.size(); ++i) {
        hashes[i] = mix_id(id_at(i));
    }
}

} // namespace mazesoba::detail
