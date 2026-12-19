#include "counters.hpp"
#include <mazesoba/detail/node_search.hpp>

#include <algorithm>
#include <array>
#include <chrono>
#include <iomanip>
#include <iostream>
#include <random>
#include <stdexcept>
#include <vector>

namespace {
using word = std::uint64_t;

// Keep the same key offsets as the two 512-byte sparse node layouts.
template <unsigned N>
struct alignas(64) node {
    word header[N == 31 ? 1 : 2];
    word keys[N];
    std::byte rest[512 - sizeof(header) - sizeof(keys)];
};

template <unsigned N>
unsigned count_less(const node<N>& n, unsigned used, word key) {
    word count = 0;
    for (unsigned i = 0; i < N; ++i) {
        count += (i < used) & (n.keys[i] < key);
    }
    return static_cast<unsigned>(count);
}

#if defined(__AVX512F__)
// Compare unclipped scans at low occupancies with the production cutoff.
// The final overlapping block contributes at its physical bit offset.
template <bool Rank, unsigned N>
unsigned full_scan(const node<N>& n, unsigned used, word key) {
    const auto query = _mm512_set1_epi64(std::bit_cast<long long>(key));
    word mask = 0;
    for (unsigned i = 0; i < N; i += 8) {
        const auto start = std::min(i, N - 8);
        const auto values = _mm512_loadu_si512(n.keys + start);
        if constexpr (Rank) {
            mask |= word{_mm512_cmplt_epu64_mask(values, query)} << start;
        } else {
            mask |= word{_mm512_cmpge_epu64_mask(values, query)} << start;
        }
    }
    if constexpr (Rank) {
        return static_cast<unsigned>(std::popcount(mask & ((word{1} << used) - 1)));
    }
    return static_cast<unsigned>(std::countr_zero(mask | (word{1} << used)));
}
#endif

template <unsigned N>
void run(int cpu) {
    using clock = std::chrono::steady_clock;
    constexpr unsigned count = 1U << 17;
    std::array<node<N>, 64> nodes{};
    static_assert(sizeof(node<N>) == 512);
    std::vector<word> queries(count);
    std::vector<unsigned> expected(count), positions(count);
    std::mt19937_64 rng(0x73544);
    for (unsigned used = 1; used <= N; ++used) {
        for (auto& n : nodes) {
            std::generate_n(n.keys, N, [&] { return rng(); });
            std::sort(n.keys, n.keys + used);
        }
        for (unsigned i = 0; i < count; ++i) {
            const auto& keys = nodes[i % nodes.size()].keys;
            queries[i] = (rng() & 1) ? keys[rng() % used] : rng();
            expected[i] =
                static_cast<unsigned>(std::lower_bound(keys, keys + used, queries[i]) - keys);
        }
        auto measure = [&](unsigned trial, const char* method, auto search) {
            const auto start = clock::now();
            for (unsigned i = 0; i < count; ++i) {
                positions[i] = search(nodes[i % nodes.size()], used, queries[i]);
            }
            const std::chrono::duration<double, std::nano> took = clock::now() - start;
            if (positions != expected) {
                throw std::runtime_error("incorrect node lower bound");
            }
            if (trial) {
                std::cout << cpu << ',' << N << ',' << used << ',' << method << ',' << trial << ','
                          << took.count() / count << '\n';
            }
        };
        for (unsigned trial = 0; trial <= 7; ++trial) {
            measure(trial, "scalar", [](const auto& n, unsigned length, word key) {
                return mazesoba::detail::scalar_lower_bound(n.keys, length, key);
            });
            measure(trial, "count", [](const auto& n, unsigned length, word key) {
                return count_less(n, length, key);
            });
            measure(trial, "simd", [](const auto& n, unsigned length, word key) {
                return mazesoba::detail::node_lower_bound<true>(n.keys, length, key);
            });
#if defined(__AVX512F__)
            measure(trial, "stop", [](const auto& n, unsigned length, word key) {
                return full_scan<false>(n, length, key);
            });
            measure(trial, "rank", [](const auto& n, unsigned length, word key) {
                return full_scan<true>(n, length, key);
            });
#endif
        }
    }
}
} // namespace

int main() {
    const int cpu = bench::pin_cpu(-1);
    std::cout << std::fixed << std::setprecision(3)
              << "cpu,capacity,used,method,trial,ns_per_query\n";
    run<31>(cpu);
    run<40>(cpu);
}
