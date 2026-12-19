#pragma once

#include <array>
#include <cstdint>
#include <stdexcept>
#include <system_error>

#ifdef __linux__
#include <linux/perf_event.h>
#include <sched.h>
#include <sys/ioctl.h>
#include <sys/syscall.h>
#include <unistd.h>
#endif

namespace bench {

inline int pin_cpu(int chosen) {
#ifdef __linux__
    if (chosen < 0) {
        chosen = sched_getcpu();
    }
    if (chosen < 0 || chosen >= CPU_SETSIZE) {
        throw std::invalid_argument("invalid CPU");
    }
    cpu_set_t set;
    CPU_ZERO(&set);
    CPU_SET(chosen, &set);
    if (sched_setaffinity(0, sizeof(set), &set) < 0) {
        throw std::system_error(errno, std::generic_category(), "sched_setaffinity");
    }
#else
    if (chosen >= 0) {
        throw std::invalid_argument("CPU affinity requires Linux");
    }
#endif
    return chosen;
}

// Grouped userspace counters. Enable only for throughput batches so startup,
// prefill, untimed setup commands and the latency pass are all excluded.
class counters {
public:
    using values = std::array<std::uint64_t, 6>;

    counters() = default;
    counters(const counters&) = delete;
    counters& operator=(const counters&) = delete;
    ~counters() {
#ifdef __linux__
        for (const auto fd : fds_) {
            if (fd >= 0) {
                close(fd);
            }
        }
#endif
    }

    void open_group() {
#ifdef __linux__
        constexpr std::array events{PERF_COUNT_HW_CPU_CYCLES,          PERF_COUNT_HW_INSTRUCTIONS,
                                    PERF_COUNT_HW_CACHE_REFERENCES,    PERF_COUNT_HW_CACHE_MISSES,
                                    PERF_COUNT_HW_BRANCH_INSTRUCTIONS, PERF_COUNT_HW_BRANCH_MISSES};
        for (std::size_t i = 0; i < events.size(); ++i) {
            perf_event_attr attr{};
            attr.size = sizeof(attr);
            attr.type = PERF_TYPE_HARDWARE;
            attr.config = events[i];
            attr.disabled = i == 0;
            attr.exclude_kernel = attr.exclude_hv = 1;
            attr.read_format =
                PERF_FORMAT_GROUP | PERF_FORMAT_TOTAL_TIME_ENABLED | PERF_FORMAT_TOTAL_TIME_RUNNING;
            fds_[i] = static_cast<int>(
                syscall(SYS_perf_event_open, &attr, 0, -1, fds_[0], PERF_FLAG_FD_CLOEXEC));
            if (fds_[i] == -1) {
                throw std::system_error(errno, std::generic_category(), "perf_event_open");
            }
        }
#else
        throw std::invalid_argument("--perf requires Linux");
#endif
    }

    void begin() const {
#ifdef __linux__
        if (fds_[0] >= 0 && ioctl(fds_[0], PERF_EVENT_IOC_ENABLE, PERF_IOC_FLAG_GROUP) < 0) {
            throw std::system_error(errno, std::generic_category(), "perf enable");
        }
#endif
    }

    void end() const {
#ifdef __linux__
        if (fds_[0] >= 0 && ioctl(fds_[0], PERF_EVENT_IOC_DISABLE, PERF_IOC_FLAG_GROUP) < 0) {
            throw std::system_error(errno, std::generic_category(), "perf disable");
        }
#endif
    }

    [[nodiscard]] values read_group() const {
#ifdef __linux__
        if (fds_[0] >= 0) {
            struct {
                std::uint64_t count, enabled, running;
                values events;
            } data{};
            if (read(fds_[0], &data, sizeof(data)) != sizeof(data) ||
                data.count != data.events.size() || !data.running || data.enabled != data.running) {
                throw std::runtime_error(
                    "perf group unavailable or multiplexed, retry without --perf");
            }
            return data.events;
        }
#endif
        return {};
    }

private:
#ifdef __linux__
    std::array<int, 6> fds_{-1, -1, -1, -1, -1, -1};
#endif
};

} // namespace bench
