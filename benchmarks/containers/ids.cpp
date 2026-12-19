#include "runner.hpp"

#include <mazesoba/detail/grouped_id_index.hpp>
#include <mazesoba/detail/id_index.hpp>

#include <absl/container/flat_hash_map.h>
#include <boost/unordered/unordered_flat_map.hpp>
#include <folly/container/F14Map.h>

namespace bench::containers {
namespace {
static_assert(FOLLY_F14_VECTOR_INTRINSICS_AVAILABLE, "F14 requires the SIMD implementation");

// Same ID offset and record stride as a 64/64 book. Every competitor has the
// same order array, excluded from the additional bytes reported for the index.
struct record {
    u64 remaining;
    mazesoba::order_id id;
    slot level, prev, next;
    mazesoba::side side;
};
static_assert(sizeof(record) == 32);

template <class Table>
struct native_ids {
    Table table;

    slot find(u64 key, const auto& orders) const { return table.lookup({key}, orders).slot; }

    slot remove(u64 key, const auto& orders) {
        const auto pos = table.lookup({key}, orders);
        check(pos.slot != none);
        table.erase(pos.bucket, orders);
        return pos.slot;
    }

    void add(u64 key, slot id, const auto& orders) {
        const auto pos = table.lookup({key}, orders);
        check(pos.slot == none);
        table.insert(pos, id);
    }
};

template <class Map>
struct external_ids {
    Map table;

    slot find(u64 key, const auto&) const {
        const auto it = table.find(key);
        return it == table.end() ? none : it->second;
    }

    slot remove(u64 key, const auto&) {
        auto it = table.find(key);
        check(it != table.end());
        const auto id = it->second;
        table.erase(it);
        return id;
    }

    void add(u64 key, slot id, const auto&) { check(table.try_emplace(key, id).second); }
};

struct trace {
    struct change {
        u64 old_key, new_key;
    };
    std::vector<u64> initial, hits, misses, final;
    std::vector<slot> expected_hits, expected_changes;
    std::vector<change> changes;

    trace(settings& cfg, unsigned n, bool scrambled) {
        // Scrambling permutes the 64-bit words without creating duplicate IDs.
        const auto base = cfg.rng();
        auto next = [=, serial = base]() mutable {
            auto key = serial++;
            if (scrambled) {
                key ^= key >> 30;
                key *= 0xbf58476d1ce4e5b9ULL;
                key ^= key >> 27;
                key *= 0x94d049bb133111ebULL;
                key ^= key >> 31;
            }
            return key;
        };
        initial.resize(n);
        std::generate(initial.begin(), initial.end(), std::ref(next));
        // Keep misses and replacements disjoint from the initial IDs.
        const unsigned queries = cfg.quick ? 1024 : 262144;
        for (unsigned i = 0; i < queries; ++i) {
            const auto id = static_cast<slot>(cfg.rng() % n);
            hits.push_back(initial[id]);
            expected_hits.push_back(id);
            misses.push_back(next());
        }
        final = initial;
        const unsigned count = cfg.quick ? 2048 : std::max(524288u, 2 * n);
        changes.reserve(count);
        expected_changes.reserve(count);
        for (unsigned i = 0; i < count; ++i) {
            const auto id = static_cast<slot>(cfg.rng() % n);
            const auto key = next();
            changes.push_back({final[id], key});
            expected_changes.push_back(id);
            final[id] = key;
        }
    }

    void run(replay& r, auto& index) const {
        std::vector<record> orders(initial.size());
        for (slot i = 0; i < orders.size(); ++i) {
            orders[i].id = {initial[i]};
            orders[i].remaining = initial[i] ^ i;
            index.add(initial[i], i, orders);
        }

        // Warm up all lookup paths, without changing the occupancy.
        for (unsigned i = 0; i < 1024; ++i) {
            check(index.find(hits[i], orders) == expected_hits[i]);
            check(index.find(misses[i], orders) == none);
        }

        const auto count = static_cast<unsigned>(hits.size());
        std::vector<slot> out(count);
        r.measure("hit", count, [&](unsigned i) { out[i] = index.find(hits[i], orders); });
        check(out == expected_hits);
        r.measure("miss", count, [&](unsigned i) { out[i] = index.find(misses[i], orders); });
        check(std::ranges::all_of(out, [](slot id) { return id == none; }));

        std::vector<u64> values(count);
        r.measure("resolve", count, [&](unsigned i) {
            const auto id = index.find(hits[i], orders);
            check(id != none);
            values[i] = orders[id].remaining;
        });
        for (unsigned i = 0; i < count; ++i) {
            check(values[i] == (hits[i] ^ expected_hits[i]));
        }

        out.resize(changes.size());
        r.measure("replace", static_cast<unsigned>(changes.size()), [&](unsigned i) {
            const auto [old_key, new_key] = changes[i];
            const auto id = index.remove(old_key, orders);
            orders[id].id = {new_key};
            index.add(new_key, id, orders);
            out[i] = id;
        });
        check(out == expected_changes);
        for (slot i = 0; i < orders.size(); ++i) {
            check(orders[i].id.value == final[i] && index.find(final[i], orders) == i);
        }
    }
};

template <template <class...> class Map>
void compare(group& g, const trace& input, std::string_view name, unsigned reserve) {
    using normal = Map<u64, slot>;
    using counted = Map<u64, slot, typename normal::hasher, typename normal::key_equal,
                        tracked<std::pair<const u64, slot>>>;
    g.add(name, [&input, reserve]<bool Track>(replay& r) {
        external_ids<std::conditional_t<Track, counted, normal>> index;
        index.table.reserve(reserve);
        input.run(r, index);
    });
}

void compare(settings& cfg, unsigned n, bool scrambled) {
    const trace input(cfg, n, scrambled);
    group g(cfg, "id", 64, n, 0, scrambled ? "scrambled" : "sequential");
    g.add("mazesoba.id_index", [&]<bool>(replay& r) {
        native_ids<mazesoba::detail::id_index> index{{n, r.resource()}};
        input.run(r, index);
    });
    g.add("mazesoba.grouped_id_index", [&]<bool>(replay& r) {
        native_ids<mazesoba::detail::grouped_id_index<>> index{{n, r.resource()}};
        input.run(r, index);
    });
    compare<boost::unordered_flat_map>(g, input, "boost.unordered_flat_map", n);
    compare<absl::flat_hash_map>(g, input, "absl.flat_hash_map", n);
    compare<folly::F14FastMap>(g, input, "folly.F14FastMap", n);
    compare<boost::unordered_flat_map>(g, input, "boost.unordered_flat_map.2n", 2 * n);
    compare<absl::flat_hash_map>(g, input, "absl.flat_hash_map.2n", 2 * n);
    compare<folly::F14FastMap>(g, input, "folly.F14FastMap.2n", 2 * n);
    g.run();
}
} // namespace

void ids(settings& cfg) {
    for (bool scrambled : {false, true}) {
        if (cfg.quick) {
            compare(cfg, 256, scrambled);
        } else {
            for (unsigned n : {10'000u, 100'000u, 1'000'000u}) {
                compare(cfg, n, scrambled);
            }
        }
    }
}
} // namespace bench::containers
