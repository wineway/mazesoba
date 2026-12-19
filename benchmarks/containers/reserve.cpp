#include "runner.hpp"

#include <boost/unordered/unordered_flat_map.hpp>

#include <iostream>

// Does reserve(2N) suppress allocations over a long stream of cancel/post
// pairs? No timings here. Stop at the first new request or the stated limit.
int main() {
    using namespace bench::containers;
    constexpr slot n = 100'000;
    constexpr u64 limit = 500'000'000;
    using normal = boost::unordered_flat_map<u64, slot>;
    using counted = boost::unordered_flat_map<u64, slot, normal::hasher, normal::key_equal,
                                              tracked<std::pair<const u64, slot>>>;
    counted ids;
    ids.reserve(2 * n);
    std::vector<u64> live(n);
    for (slot i = 0; i < n; ++i) {
        live[i] = i;
        ids.try_emplace(i, i);
    }
    std::mt19937_64 rng(0x6d617a65);
    const auto before = allocations.calls;
    allocations.peak = allocations.bytes;
    auto report = [&](u64 count) {
        std::cout << count << ',' << ids.size() << ',' << ids.bucket_count() << ','
                  << ids.max_load() << ',' << allocations.calls - before << ',' << allocations.bytes
                  << ',' << allocations.peak << '\n';
    };
    std::cout << "replacements,live,buckets,max_load,allocations,bytes,peak_bytes\n";
    report(0);
    for (u64 i = 1; i <= limit; ++i) {
        const auto id = static_cast<slot>(rng() % n);
        auto it = ids.find(live[id]);
        check(it != ids.end() && it->second == id);
        ids.erase(it);
        live[id] = n + i - 1;
        check(ids.try_emplace(live[id], id).second);
        if (allocations.calls != before || i == limit) {
            report(i);
            break;
        }
    }
}
