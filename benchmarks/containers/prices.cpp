#include "runner.hpp"

#include <mazesoba/detail/price_index.hpp>

#include <absl/container/btree_map.h>
#include <boost/container/flat_map.hpp>
#include <boost/container/map.hpp>
#include <folly/container/sorted_vector_types.h>

#include <numeric>

namespace bench::containers {
namespace {
using mazesoba::tree_kind;
constexpr auto ask = mazesoba::side::sell;

template <class Key, tree_kind Tree>
struct sparse_prices {
    using tree = mazesoba::detail::sparse_tree<Key, Tree>;
    typename tree::arena nodes;
    tree table;

    sparse_prices(unsigned n, std::pmr::memory_resource* resource)
        : nodes(tree::node_capacity(n, 2), resource) {}

    slot find(Key key) const { return table.find(nodes, key); }
    slot get(Key key, slot id) {
        return table.get_or_insert(nodes, key, [id] { return id; });
    }
    void erase(Key key) { table.erase(nodes, key); }

    slot pop(Key key) {
        const auto id = table.template best<false>(nodes);
        erase(key);
        return id;
    }

    void scan(auto visit) const { table.template visit<false>(nodes, visit); }
};

template <class Key>
struct hybrid_prices {
    mazesoba::detail::price_index<Key> table;

    slot get(Key key, slot id) {
        return table.template get_or_insert<ask>(key, [id] { return id; });
    }
    void erase(Key key) { table.template erase<ask>(key); }

    slot pop(Key key) {
        const auto id = table.template best<ask>();
        erase(key);
        return id;
    }

    void scan(auto visit) const { table.template visit<ask>(visit); }
};

template <class Map>
struct external_prices {
    using Key = typename Map::key_type;
    Map table;

    slot find(Key key) const {
        const auto it = table.find(key);
        return it == table.end() ? none : it->second;
    }

    slot get(Key key, slot id) { return table.try_emplace(key, id).first->second; }
    void erase(Key key) { table.erase(key); }

    slot pop(Key) {
        const auto it = table.begin();
        const auto id = it->second;
        table.erase(it);
        return id;
    }

    void scan(auto visit) const {
        for (const auto& entry : table) {
            visit(entry.second);
        }
    }
};

template <class Key>
struct trace {
    struct change {
        Key from, to;
        slot id;
    };
    std::vector<Key> initial, hits, misses, final;
    std::vector<slot> expected_hits, sorted;
    std::vector<change> changes;
    Key start{};

    trace(settings& cfg, unsigned n, unsigned width) {
        // Half of the possible prices are occupied. Draw replacements from
        // the inactive half and recycle the vacated price into that half.
        std::vector<Key> keys;
        for (unsigned i = 0; i < 2 * n; ++i) {
            const auto rank = Key{i + 1};
            if (width) {
                keys.push_back((Key{1} << (8 * sizeof(Key) - 2)) + rank);
            } else {
                keys.push_back((rank << (8 * sizeof(Key) - 32)) | rank);
            }
        }
        start = width ? keys[n - width / 2] : 0;
        std::shuffle(keys.begin(), keys.end(), cfg.rng);
        initial.assign(keys.begin(), keys.begin() + n);
        std::sort(initial.begin(), initial.end());
        final = initial;
        const unsigned lookups = cfg.quick ? 1024 : 131072;
        for (unsigned i = 0; i < lookups; ++i) {
            const auto id = static_cast<slot>(cfg.rng() % n);
            hits.push_back(initial[id]);
            misses.push_back(keys[n + id]);
            expected_hits.push_back(id);
        }
        // Limit the time spent moving large sorted arrays. Use identical
        // counts for all candidates in each group.
        const unsigned count = cfg.quick ? 1024 : (n >= 100'000 ? 16384 : 65536);
        changes.reserve(count);
        for (unsigned i = 0; i < count; ++i) {
            const auto id = static_cast<slot>(cfg.rng() % n);
            auto& vacant = keys[n + cfg.rng() % n];
            changes.push_back({final[id], vacant, id});
            std::swap(final[id], vacant);
        }
        sorted.resize(n);
        std::iota(sorted.begin(), sorted.end(), 0u);
        std::sort(sorted.begin(), sorted.end(),
                  [&](slot a, slot b) { return final[a] < final[b]; });
    }

    void run(replay& r, auto& index) const {
        const auto n = static_cast<unsigned>(initial.size());
        for (slot i = 0; i < n; ++i) {
            check(index.get(initial[i], i) == i);
        }
        for (unsigned i = 0; i < 1024; ++i) {
            check(index.get(hits[i], none) == expected_hits[i]);
        }
        std::vector<slot> out(hits.size());
        if constexpr (requires { index.find(Key{}); }) {
            if (!start) {
                r.measure("hit", static_cast<unsigned>(hits.size()),
                          [&](unsigned i) { out[i] = index.find(hits[i]); });
                check(out == expected_hits);
                r.measure("miss", static_cast<unsigned>(misses.size()),
                          [&](unsigned i) { out[i] = index.find(misses[i]); });
                check(std::ranges::all_of(out, [](slot id) { return id == none; }));
            }
        }
        r.measure("existing", static_cast<unsigned>(hits.size()),
                  [&](unsigned i) { out[i] = index.get(hits[i], none); });
        check(out == expected_hits);

        out.resize(changes.size());
        r.measure("replace", static_cast<unsigned>(changes.size()), [&](unsigned i) {
            const auto& c = changes[i];
            index.erase(c.from);
            out[i] = index.get(c.to, c.id);
        });
        for (std::size_t i = 0; i < changes.size(); ++i) {
            check(out[i] == changes[i].id);
        }

        const auto scans = std::max(10u, static_cast<unsigned>(hits.size()) * 8 / n);
        out.resize(scans * n);
        r.measure(
            "scan", scans,
            [&](unsigned i) {
                auto* dst = out.data() + i * n;
                index.scan([&](slot id) { *dst++ = id; });
                check(dst == out.data() + (i + 1) * n);
            },
            n);
        for (unsigned i = 0; i < scans; ++i) {
            check(std::equal(sorted.begin(), sorted.end(), out.begin() + i * n));
        }
        for (slot i = 0; i < n; ++i) {
            check(index.get(final[i], none) == i);
        }

        // The book knows the current best price. An iterator-based map can
        // erase begin() directly, while price_index removes by that price.
        const unsigned count = std::min(4096u, n);
        std::vector<Key> best(count);
        for (unsigned i = 0; i < count; ++i) {
            best[i] = final[sorted[i]];
        }
        r.measure("drain", count, [&](unsigned i) { out[i] = index.pop(best[i]); });
        check(std::equal(out.begin(), out.begin() + count, sorted.begin()));
        auto pos = count;
        index.scan([&](slot id) { check(pos < n && sorted[pos++] == id); });
        check(pos == n);
    }
};

template <template <class...> class Map, class Key>
void compare(group& g, const trace<Key>& input, std::string_view name) {
    using normal = Map<Key, slot>;
    using counted = Map<Key, slot, std::less<Key>, tracked<typename normal::value_type>>;
    g.add(name, [&input]<bool Track>(replay& r) {
        external_prices<std::conditional_t<Track, counted, normal>> index;
        if constexpr (requires { index.table.reserve(0); }) {
            index.table.reserve(input.initial.size());
        }
        input.run(r, index);
    });
}

template <class Key>
void compare(settings& cfg, unsigned n, unsigned width) {
    const trace<Key> input(cfg, n, width);
    group g(cfg, "price", sizeof(Key) * 8, n, width,
            !width ? "sparse" : (width == 2 * n ? "dense" : "mixed"));
    g.add("mazesoba.bplus", [&]<bool>(replay& r) {
        sparse_prices<Key, tree_kind::bplus> index(n, r.resource());
        input.run(r, index);
    });
    g.add("mazesoba.btree", [&]<bool>(replay& r) {
        sparse_prices<Key, tree_kind::btree> index(n, r.resource());
        input.run(r, index);
    });
    if (width) {
        g.add("mazesoba.hybrid", [&]<bool>(replay& r) {
            hybrid_prices<Key> index{{n, input.start, width, r.resource()}};
            input.run(r, index);
        });
    }
    compare<absl::btree_map>(g, input, "absl.btree_map");
    compare<boost::container::map>(g, input, "boost.map");
    compare<boost::container::flat_map>(g, input, "boost.flat_map");
    compare<folly::sorted_vector_map>(g, input, "folly.sorted_vector_map");
    g.run();
}
} // namespace

void prices(settings& cfg) {
    const unsigned width = cfg.quick ? 512 : 8192;
    compare<u64>(cfg, width / 2, width);
    compare<u64>(cfg, width, width);
    compare<u64>(cfg, cfg.quick ? 256 : 100'000, 0);
    compare<mazesoba::uint128_t>(cfg, cfg.quick ? 256 : 100'000, 0);
}
} // namespace bench::containers
