#include "runner.hpp"

#include <mazesoba/detail/bitmap.hpp>

#include <boost/dynamic_bitset.hpp>
#include <boost/pool/simple_segregated_storage.hpp>

#include <numeric>
#include <set>

namespace bench::containers {
namespace {

void compare_bitmap(settings& cfg, unsigned width, unsigned live) {
    struct change {
        slot from, to;
    };
    std::vector<slot> bits(width);
    std::iota(bits.begin(), bits.end(), 0u);
    std::shuffle(bits.begin(), bits.end(), cfg.rng);
    const std::vector<slot> initial(bits.begin(), bits.begin() + live);
    std::set<slot> reference(initial.begin(), initial.end());
    const auto count = cfg.quick ? 1024u : 262144u;
    std::vector<change> changes;
    std::vector<slot> expected;
    changes.reserve(count);
    expected.reserve(count);
    for (unsigned i = 0; i < count; ++i) {
        auto& a = bits[cfg.rng() % live];
        auto& b = bits[live + cfg.rng() % (width - live)];
        changes.push_back({a, b});
        reference.erase(a);
        reference.insert(b);
        expected.push_back(*reference.begin());
        std::swap(a, b);
    }
    auto run = [&](replay& r, auto& bitmap, auto first) {
        for (auto bit : initial) {
            bitmap.set(bit);
        }
        std::vector<slot> out(count);
        r.measure("replace_best", count, [&](unsigned i) {
            bitmap.reset(changes[i].from);
            bitmap.set(changes[i].to);
            out[i] = static_cast<slot>(first());
        });
        check(out == expected);
        for (auto bit : reference) {
            check(first() == bit);
            bitmap.reset(bit);
        }
        check(static_cast<slot>(first()) == none);
    };
    group g(cfg, "bitmap", 64, live, width, live * 2 == width ? "dense" : "sparse");
    g.add("mazesoba.bitmap", [&]<bool>(replay& r) {
        mazesoba::detail::bitmap bitmap(width, r.resource());
        run(r, bitmap, [&] { return bitmap.best<false>(); });
    });
    g.add("boost.dynamic_bitset", [&]<bool Track>(replay& r) {
        using alloc = std::conditional_t<Track, tracked<u64>, std::allocator<u64>>;
        boost::dynamic_bitset<u64, alloc> bitmap(width);
        run(r, bitmap, [&] { return bitmap.find_first(); });
    });
    g.run();
}

// The first word can hold Boost's free pointer. Both pools expose 32-bit
// slots backed by identical, contiguous, 32-byte records.
struct chunk {
    void* free;
    u64 id;
    slot next;
    slot padding[3];
};
static_assert(sizeof(chunk) == 32 && std::is_standard_layout_v<chunk>);

class boost_pool {
public:
    boost_pool(unsigned n, std::pmr::memory_resource* resource) : data_(n, resource) {
        free_.add_block(data_.data(), data_.size() * sizeof(chunk), sizeof(chunk));
    }

    void release(slot id) { free_.free(&data_[id]); }
    slot acquire() { return static_cast<slot>(static_cast<chunk*>(free_.malloc()) - data_.data()); }
    chunk& operator[](slot id) { return data_[id]; }

private:
    std::pmr::vector<chunk> data_;
    boost::simple_segregated_storage<std::size_t> free_;
};

void compare_pool(settings& cfg, unsigned n) {
    constexpr unsigned batch = 64;
    std::vector<slot> order(n);
    std::iota(order.begin(), order.end(), 0u);
    std::shuffle(order.begin(), order.end(), cfg.rng);
    auto run = [&](replay& r, auto& pool) {
        for (slot i = 0; i < n; ++i) {
            check(pool.acquire() == i);
            pool[i].id = i;
        }
        std::vector<slot> out(n);
        r.measure(
            "recycle64", n / batch,
            [&](unsigned i) {
                const auto offset = i * batch;
                for (unsigned j = 0; j < batch; ++j) {
                    pool.release(order[offset + j]);
                }
                for (unsigned j = 0; j < batch; ++j) {
                    out[offset + j] = pool.acquire();
                }
            },
            batch);
        for (unsigned i = 0; i < n; ++i) {
            check(out[i] == order[i ^ (batch - 1)]);
            check(pool[i].id == i);
        }
    };
    group g(cfg, "pool", 32, n, 0, "shuffled");
    g.add("mazesoba.pool", [&]<bool>(replay& r) {
        mazesoba::detail::pool<chunk, &chunk::next> pool(n, r.resource());
        run(r, pool);
    });
    g.add("boost.simple_segregated_storage", [&]<bool>(replay& r) {
        boost_pool pool(n, r.resource());
        run(r, pool);
    });
    g.run();
}
} // namespace

void bitmaps(settings& cfg) {
    for (const auto width : {8192u, 1u << 20}) {
        compare_bitmap(cfg, width, 64);
        compare_bitmap(cfg, width, width / 2);
        if (cfg.quick) {
            break;
        }
    }
}

void pools(settings& cfg) {
    compare_pool(cfg, cfg.quick ? 4096 : 131072);
    if (!cfg.quick) {
        compare_pool(cfg, 1u << 20);
    }
}
} // namespace bench::containers
