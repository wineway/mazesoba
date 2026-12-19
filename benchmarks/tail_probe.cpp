// Standalone Linux/x86 diagnostic for docs/million-order-tail.md.
// The raw events are specific to Rocket Lake. Never use this as the latency benchmark.
#include "counters.hpp"
#include "digest.hpp"
#include "workload.hpp"

#include <algorithm>
#include <array>
#include <atomic>
#include <charconv>
#include <chrono>
#include <cstdio>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string_view>
#include <system_error>
#include <vector>

#include <cpuid.h>
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/resource.h>
#include <x86intrin.h>

namespace {
using bench::u64;
constexpr unsigned count = 524288;
using values = std::array<u64, 6>;

unsigned parse(std::string_view text) {
    unsigned value{};
    const auto end = text.data() + text.size();
    const auto result = std::from_chars(text.data(), end, value);
    if (result.ec != std::errc{} || result.ptr != end) {
        throw std::invalid_argument("expected an unsigned integer");
    }
    return value;
}

u64 check_platform() {
    unsigned a, b, c, d;
    __cpuid(0, a, b, c, d);
    if (a < 0x15 || b != signature_INTEL_ebx || c != signature_INTEL_ecx ||
        d != signature_INTEL_edx) {
        throw std::runtime_error("expected Intel CPUID with leaf 0x15");
    }
    __cpuid(1, a, b, c, d);
    if ((a & 0x0fff0ff0) != 0x000a0670) {
        throw std::runtime_error("raw counters require Intel family 6 model 0xA7");
    }
    __cpuid_count(0x15, 0, a, b, c, d);
    if (!a || !b || !c) {
        throw std::runtime_error("missing TSC frequency");
    }
    return static_cast<u64>(c) * b / a;
}

// Use the Linux perf mmap protocol. Even a pinned task can be descheduled
// and return with a different counter index or offset.
struct event {
    int fd = -1;
    volatile perf_event_mmap_page* page = nullptr;
    std::size_t size = static_cast<std::size_t>(sysconf(_SC_PAGESIZE));

    event() = default;
    event(const event&) = delete;
    event& operator=(const event&) = delete;
    ~event() {
        if (page) {
            munmap(const_cast<perf_event_mmap_page*>(page), size);
        }
        if (fd >= 0) {
            close(fd);
        }
    }

    void open(unsigned type, u64 config, bool kernel, int group) {
        perf_event_attr attr{};
        attr.size = sizeof(attr);
        attr.type = type;
        attr.config = config;
        attr.disabled = attr.pinned = group == -1;
        attr.exclude_user = kernel;
        attr.exclude_kernel = !kernel;
        attr.read_format = PERF_FORMAT_TOTAL_TIME_ENABLED | PERF_FORMAT_TOTAL_TIME_RUNNING;
        fd = static_cast<int>(
            syscall(SYS_perf_event_open, &attr, 0, -1, group, PERF_FLAG_FD_CLOEXEC));
        if (fd < 0) {
            throw std::system_error(errno, std::generic_category(), "perf_event_open");
        }
        void* mapping = mmap(nullptr, size, PROT_READ, MAP_SHARED, fd, 0);
        if (mapping == MAP_FAILED) {
            throw std::system_error(errno, std::generic_category(), "perf mmap");
        }
        page = static_cast<perf_event_mmap_page*>(mapping);
        if (!page->cap_user_rdpmc || !page->pmc_width || page->pmc_width > 64) {
            throw std::runtime_error("RDPMC unavailable");
        }
    }

    u64 value() const {
        for (;;) {
            const unsigned seq = page->lock;
            if (seq & 1U) {
                continue;
            }
            std::atomic_signal_fence(std::memory_order_acquire);
            const unsigned index = page->index;
            const auto base = static_cast<u64>(page->offset);
            const unsigned shift = 64U - page->pmc_width;
            const u64 raw = index ? __rdpmc(static_cast<int>(index - 1)) : 0;
            std::atomic_signal_fence(std::memory_order_acq_rel);
            if (page->lock == seq) {
                if (!index) {
                    throw std::runtime_error("pinned perf group is not scheduled");
                }
                return base + static_cast<u64>(static_cast<std::int64_t>(raw << shift) >> shift);
            }
        }
    }
};

struct group {
    std::array<event, std::tuple_size_v<values>> events;

    group() {
        events[0].open(PERF_TYPE_HARDWARE, PERF_COUNT_HW_INSTRUCTIONS, false, -1);
        const int leader = events[0].fd;
        events[1].open(PERF_TYPE_HARDWARE, PERF_COUNT_HW_CPU_CYCLES, false, leader);
        events[2].open(PERF_TYPE_HARDWARE, PERF_COUNT_HW_REF_CPU_CYCLES, false, leader);
        events[3].open(PERF_TYPE_HARDWARE, PERF_COUNT_HW_CPU_CYCLES, true, leader);
        events[4].open(PERF_TYPE_RAW, 0x060006a3, false, leader); // CYCLE_ACTIVITY.STALLS_L3_MISS
#ifdef MAZESOBA_TAIL_ALL_LOADS
        events[5].open(PERF_TYPE_RAW, 0x140014a3, false, leader); // CYCLE_ACTIVITY.STALLS_MEM_ANY
#else
        events[5].open(PERF_TYPE_RAW, 0x20d1, false, leader); // MEM_LOAD_RETIRED.L3_MISS
#endif
        if (ioctl(leader, PERF_EVENT_IOC_ENABLE, PERF_IOC_FLAG_GROUP) < 0) {
            throw std::system_error(errno, std::generic_category(), "enable perf group");
        }
        snapshot();
    }

    values snapshot() const {
        values result{};
        _mm_lfence();
        for (std::size_t i = 0; i < result.size(); ++i) {
            result[i] = events[i].value();
        }
        _mm_lfence();
        return result;
    }

    void finish() const {
        if (ioctl(events[0].fd, PERF_EVENT_IOC_DISABLE, PERF_IOC_FLAG_GROUP) < 0) {
            throw std::system_error(errno, std::generic_category(), "disable perf group");
        }
        for (const auto& counter : events) {
            struct {
                u64 total, enabled, running;
            } data{};
            if (read(counter.fd, &data, sizeof(data)) != sizeof(data) || !data.running ||
                data.running != data.enabled) {
                throw std::runtime_error("unavailable or multiplexed perf group");
            }
        }
    }
};

u64 now() {
    using namespace std::chrono;
    return static_cast<u64>(
        duration_cast<nanoseconds>(steady_clock::now().time_since_epoch()).count());
}

struct sampler {
    struct sample {
        u64 start, ns;
        values counters;
        u64 window;
        unsigned before, after;
    };
    std::vector<sample> data = std::vector<sample>(count);
    rusage start{}, finish{};
    u64 hz = check_platform();
    u64 interval = 0;
    int fd = -1;
    bool wait_for_peer = false;

    sampler() = default;
    sampler(const sampler&) = delete;
    sampler& operator=(const sampler&) = delete;
    ~sampler() {
        if (fd >= 0) {
            close(fd);
        }
    }

    void observe(unsigned us, const char* path) {
        if (!us) {
            throw std::invalid_argument("expected a positive frequency sampling interval");
        }
        interval = static_cast<u64>(us) * 1000;
        fd = open(path, O_RDONLY | O_CLOEXEC);
        if (fd < 0) {
            throw std::system_error(errno, std::generic_category(), "open uncore frequency");
        }
    }

    unsigned khz() const {
        char buffer[32];
        const auto n = pread(fd, buffer, sizeof(buffer), 0);
        if (n < 2 || buffer[n - 1] != '\n') {
            throw std::runtime_error("cannot read uncore frequency");
        }
        return parse({buffer, static_cast<std::size_t>(n - 1)});
    }

    template <class Operation>
    void run(Operation op) {
        if (wait_for_peer) {
            // Both processes have finished prefill before either one starts timing.
            std::fputs("ready\n", stderr);
            std::fflush(stderr);
            if (std::getchar() != 'G') {
                throw std::runtime_error("missing start signal");
            }
        }
        group pmu;
        unsigned last = interval ? khz() : 0;
        u64 begin = now();
        getrusage(RUSAGE_THREAD, &start);
        for (unsigned i = 0; i < count; ++i) {
            const auto before = pmu.snapshot();
            const u64 t = now();
            op(i);
            const u64 end = now();
            const auto after = pmu.snapshot();
            auto& s = data[i];
            s.start = t;
            s.ns = end - t;
            for (std::size_t j = 0; j < before.size(); ++j) {
                s.counters[j] = after[j] - before[j];
            }
            // Sampling is triggered by elapsed time, independent of the PMU classification.
            if (interval && end - begin >= interval) {
                s.window = end - begin;
                s.before = last;
                last = khz();
                s.after = last;
                begin = now();
            }
        }
        getrusage(RUSAGE_THREAD, &finish);
        pmu.finish();
    }

    void report(u64 digest) const {
        std::printf("# digest=%lu hz=%lu minor=%ld major=%ld voluntary=%ld involuntary=%ld\n",
                    digest, hz, finish.ru_minflt - start.ru_minflt,
                    finish.ru_majflt - start.ru_majflt, finish.ru_nvcsw - start.ru_nvcsw,
                    finish.ru_nivcsw - start.ru_nivcsw);
        std::puts("start_ns,ns,instructions,cycles,ref_cycles,kernel_cycles,l3_stall,"
#ifdef MAZESOBA_TAIL_ALL_LOADS
                  "load_stall,"
#else
                  "l3_miss,"
#endif
                  "window_ns,from_khz,to_khz");
        for (const auto& s : data) {
            const auto& v = s.counters;
            std::printf("%lu,%lu,%lu,%lu,%lu,%lu,%lu,%lu,%lu,%u,%u\n", s.start, s.ns, v[0], v[1],
                        v[2], v[3], v[4], v[5], s.window, s.before, s.after);
        }
    }
};

template <mazesoba::tree_kind Tree>
void replay(sampler& probe, unsigned orders) {
    using book = mazesoba::order_book<2, 3, u64, u64, false, Tree>;
    bench::options cfg{};
    cfg.orders = orders;
    cfg.hit = cfg.width = 0;
    cfg.ops = count;
    const bench::trace<book> input(cfg);
    book b({orders, {0}, 0});
    bench::digest result;
    for (const auto& cmd : input.initial) {
        result.consume(b.apply(cmd));
    }
    for (unsigned k = 0; k < input.warmup; ++k) {
        for (const auto& cmd : input.batches[k].timed) {
            result.consume(b.apply(cmd, result));
        }
    }
    probe.run([&](unsigned i) {
        const auto& batch = input.batches[input.warmup + i / bench::batch_size];
        result.consume(b.apply(batch.timed[i % bench::batch_size], result));
        asm volatile("" : : "m"(result) : "memory");
    });
    if (result.failed || result.fills || b.size() != orders) {
        throw std::runtime_error("churn replay failed");
    }
    b.visit_orders([&](const auto& entry) {
        result.record(entry.id.value, static_cast<u64>(entry.direction));
        result.record(entry.limit.value, entry.amount.value);
    });
    probe.report(result.hash);
}

// One dependent load from a randomly permuted cycle of cache lines per interval.
void chase(sampler& probe, unsigned bytes, unsigned cpu) {
    struct alignas(64) node {
        unsigned next;
    };
    std::vector<node> nodes(bytes / sizeof(node));
    std::vector<unsigned> ids(nodes.size());
    std::iota(ids.begin(), ids.end(), 0U);
    std::mt19937_64 rng(0x6d617a65U + cpu);
    std::shuffle(ids.begin(), ids.end(), rng);
    for (std::size_t i = 0; i < ids.size(); ++i) {
        nodes[ids[i]].next = ids[(i + 1) % ids.size()];
    }
    unsigned index = ids[0];
    probe.run([&](unsigned) {
        index = nodes[index].next;
        asm volatile("" : : "r"(index) : "memory");
    });
    if (index != ids[count % ids.size()]) {
        throw std::runtime_error("incorrect final node");
    }
    probe.report(index);
}
} // namespace

int main(int argc, char** argv) try {
    const bool wait = argc == 4 && std::string_view(argv[3]) == "--wait";
    if (argc != 3 && argc != 5 && !wait) {
        throw std::invalid_argument("usage: tail_probe CPU 100000|1000000|btree|small|large "
                                    "[--wait | INTERVAL_US CURRENT_FREQ_KHZ_PATH]");
    }
    const auto cpu = parse(argv[1]);
    if (cpu >= CPU_SETSIZE) {
        throw std::invalid_argument("invalid CPU");
    }
    bench::pin_cpu(static_cast<int>(cpu));
    sampler probe;
    probe.wait_for_peer = wait;
    if (argc == 5) {
        probe.observe(parse(argv[3]), argv[4]);
    }
    const std::string_view workload = argv[2];
    if (workload == "small" || workload == "large") {
        chase(probe, workload == "small" ? 16U << 10 : 128U << 20, cpu);
    } else if (workload == "100000" || workload == "1000000") {
        replay<mazesoba::tree_kind::bplus>(probe, parse(workload));
    } else if (workload == "btree") {
        replay<mazesoba::tree_kind::btree>(probe, 1000000);
    } else {
        throw std::invalid_argument("unknown workload");
    }
} catch (const std::exception& e) {
    std::fprintf(stderr, "tail_probe: %s\n", e.what());
    return 1;
}
