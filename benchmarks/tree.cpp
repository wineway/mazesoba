#include "counters.hpp"

#include <mazesoba/detail/price_index.hpp>

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <memory_resource>
#include <random>
#include <stdexcept>
#include <vector>

namespace {
using namespace mazesoba;
using slot = detail::index;

template <class Fn>
double elapsed_ns(Fn&& run) {
    using clock = std::chrono::steady_clock;
    const auto start = clock::now();
    run();
    return std::chrono::duration<double, std::nano>(clock::now() - start).count();
}

template <representation Key>
struct workload {
    std::vector<Key> build, find, hit, erase;

    workload(unsigned count, std::mt19937& rng) {
        // Same ordering at both widths. Make the high word significant
        // and use the low 32 bits as the expected price-level slot.
        build.reserve(count);
        for (unsigned i = 0; i < count; ++i) {
            build.push_back((Key{i + 1} << (sizeof(Key) * 8 - 32)) | i);
        }
        find = hit = erase = build;
        for (auto* sequence : {&build, &find, &hit, &erase}) {
            std::shuffle(sequence->begin(), sequence->end(), rng);
        }
    }
};

[[gnu::cold, noreturn]] void mismatch() {
    throw std::runtime_error("price index did not reproduce expected slots");
}

template <tree_kind Kind, representation Key>
void measure(int cpu, unsigned trial, const workload<Key>& input) {
    using tree = detail::sparse_tree<Key, Kind>;
    const auto n = static_cast<unsigned>(input.build.size());
    typename tree::arena nodes(tree::node_capacity(n, 1), std::pmr::new_delete_resource());
    tree prices;
    const auto build = elapsed_ns([&] {
        for (auto key : input.build) {
            const auto expected = static_cast<slot>(key);
            if (prices.get_or_insert(nodes, key, [expected] { return expected; }) != expected) {
                mismatch();
            }
        }
    });
    const auto built_nodes = nodes.size();
    const auto find = elapsed_ns([&] {
        for (auto key : input.find) {
            if (prices.find(nodes, key) != static_cast<slot>(key)) {
                mismatch();
            }
        }
    });
    const auto hit = elapsed_ns([&] {
        for (auto key : input.hit) {
            if (prices.get_or_insert(nodes, key, [] { return detail::none; }) !=
                static_cast<slot>(key)) {
                mismatch();
            }
        }
    });
    const auto after_hits = nodes.size();

    // Check the complete ordered output outside each timed traversal.
    std::vector<slot> out(n);
    auto visit = [&]<bool Descending>() {
        unsigned pos = 0;
        const double time = elapsed_ns(
            [&] { prices.template visit<Descending>(nodes, [&](slot id) { out[pos++] = id; }); });
        if (pos != n) {
            mismatch();
        }
        for (unsigned i = 0; i < n; ++i) {
            if (out[i] != (Descending ? n - 1 - i : i)) {
                mismatch();
            }
        }
        return time;
    };
    double scan = 0;
    const unsigned pairs = 1'000'000 / n;
    for (unsigned i = 0; i < pairs; ++i) {
        scan += visit.template operator()<false>();
        scan += visit.template operator()<true>();
    }

    const auto erase = elapsed_ns([&] {
        for (auto key : input.erase) {
            prices.erase(nodes, key);
        }
    });
    if (!prices.empty() || nodes.size()) {
        mismatch();
    }
    if (trial != 0) {
        std::cout << cpu << ',' << sizeof(Key) * 8 << ',' << n << ',' << trial << ','
                  << (Kind == tree_kind::bplus ? "bplus" : "btree") << ','
                  << nodes.bytes() / nodes.capacity() << ',' << built_nodes << ',' << after_hits
                  << ',' << build / n << ',' << find / n << ',' << hit / n << ','
                  << scan / (2 * pairs * n) << ',' << erase / n << '\n';
    }
}

template <representation Key>
void run(int cpu, unsigned n) {
    std::mt19937 rng(0x6d617a65);
    for (unsigned trial = 0; trial <= 7; ++trial) {
        const workload<Key> input(n, rng);
        if (trial % 2 == 0) {
            measure<tree_kind::bplus>(cpu, trial, input);
            measure<tree_kind::btree>(cpu, trial, input);
        } else {
            measure<tree_kind::btree>(cpu, trial, input);
            measure<tree_kind::bplus>(cpu, trial, input);
        }
    }
}
} // namespace

int main() {
    const int cpu = bench::pin_cpu(-1);
    std::cout << std::fixed << std::setprecision(3)
              << "cpu,price_bits,levels,trial,tree,node_bytes,built_nodes,after_hits,"
                 "build_ns,find_ns,hit_ns,scan_ns,erase_ns\n";
    for (auto n : {10'000U, 100'000U, 1'000'000U}) {
        run<std::uint64_t>(cpu, n);
        run<mazesoba::uint128_t>(cpu, n);
    }
}
