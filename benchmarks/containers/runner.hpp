#pragma once

#include "../counters.hpp"

#include <mazesoba/detail/pool.hpp>
#include <mazesoba/types.hpp>

#include <algorithm>
#include <chrono>
#include <functional>
#include <memory_resource>
#include <random>
#include <string>
#include <string_view>
#include <vector>

namespace bench::containers {
using u64 = std::uint64_t;
using slot = mazesoba::detail::index;
using mazesoba::detail::none;

inline void check(bool ok) {
    if (!ok) [[unlikely]] {
        throw std::runtime_error("container replay diverged");
    }
}

// Only the third, untimed replay uses these allocators. The measured passes
// use the ordinary allocator and hash/comparison policies for each container.
class meter final : public std::pmr::memory_resource {
public:
    std::size_t bytes{}, peak{}, calls{};

private:
    void* do_allocate(std::size_t size, std::size_t align) override {
        auto* p = std::pmr::new_delete_resource()->allocate(size, align);
        bytes += size;
        peak = std::max(peak, bytes);
        ++calls;
        return p;
    }

    void do_deallocate(void* ptr, std::size_t size, std::size_t align) override {
        check(size <= bytes);
        bytes -= size;
        std::pmr::new_delete_resource()->deallocate(ptr, size, align);
    }

    bool do_is_equal(const memory_resource& other) const noexcept override {
        return this == &other;
    }
};

inline meter allocations;

template <class T>
struct tracked {
    using value_type = T;
    tracked() = default;
    template <class U>
    tracked(const tracked<U>&) noexcept {}

    T* allocate(std::size_t n) {
        return static_cast<T*>(allocations.allocate(n * sizeof(T), alignof(T)));
    }
    void deallocate(T* p, std::size_t n) { allocations.deallocate(p, n * sizeof(T), alignof(T)); }
    bool operator==(const tracked&) const = default;
};

struct settings {
    int cpu{-1};
    bool quick{}, perf{};
    unsigned trial{};
    std::mt19937_64 rng;
};

struct result {
    std::string_view operation;
    unsigned count, units;
    double ns{};
    counters::values events{};
    std::vector<std::int64_t> latency{};
    std::size_t start{}, finish{}, peak{}, calls{};
};

class replay {
public:
    explicit replay(const settings& cfg) : cfg_(cfg) {}
    enum phase { throughput, latency, memory };
    std::pmr::memory_resource* resource() const {
        return phase_ == memory ? &allocations : std::pmr::new_delete_resource();
    }

    // One latency sample per invocation, e.g. a whole scan or one replacement.
    // Normalize bulk time and PMU events by the number of units per invocation.
    template <class Function>
    void measure(std::string_view name, unsigned count, Function&& op, unsigned units = 1) {
        using clock = std::chrono::steady_clock;
        using ns = std::chrono::nanoseconds;
        if (phase_ == throughput) {
            results_.emplace_back(name, count, units);
        }
        auto& r = results_.at(cursor_++);
        check(r.operation == name && r.count == count && r.units == units);
        if (phase_ == latency) {
            r.latency.resize(count);
            for (unsigned i = 0; i < count; ++i) {
                const auto t = clock::now();
                op(i);
                const auto end = clock::now();
                r.latency[i] = std::chrono::duration_cast<ns>(end - t).count();
            }
        } else if (phase_ == memory) {
            r.start = allocations.peak = allocations.bytes;
            allocations.calls = 0;
            for (unsigned i = 0; i < count; ++i) {
                op(i);
            }
            r.finish = allocations.bytes;
            r.peak = allocations.peak;
            r.calls = allocations.calls;
        } else {
            counters pmu;
            if (cfg_.perf) {
                pmu.open_group();
            }
            pmu.begin();
            const auto start = clock::now();
            for (unsigned i = 0; i < count; ++i) {
                op(i);
            }
            const auto end = clock::now();
            pmu.end();
            r.events = pmu.read_group();
            r.ns = std::chrono::duration<double, std::nano>(end - start).count() /
                   (static_cast<double>(count) * units);
        }
    }

    void begin(phase p) {
        phase_ = p;
        cursor_ = 0;
    }
    void finish() const { check(!allocations.bytes && cursor_ == results_.size()); }
    void print(std::string_view label, std::string_view implementation);

private:
    const settings& cfg_;
    phase phase_{};
    std::size_t cursor_{};
    std::vector<result> results_;
};

// All candidates within a group receive the same immutable trace. The
// dispatch and randomized candidate ordering are both outside the timer.
class group {
public:
    group(settings& cfg, std::string_view family, unsigned bits, unsigned live, unsigned width,
          std::string_view input);

    void add(std::string_view name, auto run) {
        jobs_.emplace_back([this, name, run] {
            replay r(cfg_);
            for (auto p : {replay::throughput, replay::latency}) {
                r.begin(p);
                run.template operator()<false>(r);
                r.finish();
            }
            r.begin(replay::memory);
            run.template operator()<true>(r);
            r.finish();
            r.print(label_, name);
        });
    }

    void run() {
        std::shuffle(jobs_.begin(), jobs_.end(), cfg_.rng);
        for (auto& job : jobs_) {
            job();
        }
    }

private:
    settings& cfg_;
    std::string label_;
    std::vector<std::function<void()>> jobs_;
};

void ids(settings&);
void prices(settings&);
void bitmaps(settings&);
void pools(settings&);
} // namespace bench::containers
