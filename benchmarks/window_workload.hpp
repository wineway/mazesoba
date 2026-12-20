#pragma once

#include "workload.hpp"

#include <limits>
#include <string>

namespace bench::window {
using types = mazesoba::book_types<2, 3, u64, u64>;
using order = types::limit_order;
using command = types::command;
using mazesoba::cancel_order;
using enum mazesoba::side;

struct input {
    std::vector<command> log;
    std::size_t warm{};
    u64 start{};
    unsigned capacity{}, width{}, read_ahead{};
    [[nodiscard]] std::size_t size() const { return log.size() - warm; }

    explicit input(const options& cfg)
        : capacity(cfg.orders), width(cfg.width), read_ahead(cfg.prefetch) {
        if (!width || width > 65'536 || !capacity) {
            throw std::invalid_argument("expected width 1..65536 and positive capacity");
        }
        if (!cfg.trace_path.empty()) {
            read_trace<order>(cfg.trace_path, [&](command cmd) { log.push_back(cmd); });
            if (!std::holds_alternative<order>(log.front())) {
                throw std::invalid_argument("trace must start with a limit order");
            }
            const u64 p = std::get<order>(log.front()).limit.value;
            start = cfg.dense_start.empty()
                        ? std::min(p - std::min<u64>(p, width / 2),
                                   std::numeric_limits<u64>::max() - (width - 1))
                        : scaled_integer<u64>(cfg.dense_start);
            if (start > std::numeric_limits<u64>::max() - (width - 1)) {
                throw std::invalid_argument("window exceeds price limit");
            }
            return;
        }
        if (capacity < batch_size / 2 || !cfg.ops || cfg.ops % batch_size || cfg.hit > 100) {
            throw std::invalid_argument(
                "expected >=256 orders, a positive multiple of 512 ops and hit 0..100");
        }
        start = center - width / 2;
        log.reserve(std::size_t{capacity} + warmup_batches * batch_size + cfg.ops);
        const auto kind = cfg.workload;
        if (kind == "churn" || kind == "cold" || kind == "one" || kind == "wide") {
            stationary(cfg);
        } else if (kind == "sweeps") {
            sweeps(cfg);
        } else {
            changing(cfg);
        }
        warm = log.size() - cfg.ops;
    }

private:
    std::mt19937_64 rng{0x6d617a65};
    u64 id{};

    void stationary(options cfg) {
        const auto kind = cfg.workload;
        cfg.workload = "churn";
        if (kind == "cold") {
            cfg.hit = 0;
        }
        const generated_trace<command, order> source(cfg);
        const auto append = [&](command cmd) {
            if (auto* o = std::get_if<order>(&cmd)) {
                if (kind == "one" && o->direction == sell) {
                    o->direction = buy;
                    o->limit.value = 2 * center - 1 - o->limit.value;
                } else if (kind == "wide") {
                    if (o->direction == sell) {
                        o->limit.value += width / 4;
                    } else {
                        o->limit.value -= width / 4;
                    }
                }
            }
            log.push_back(cmd);
        };
        for (const auto& o : source.initial) {
            append(o);
        }
        for (const auto& batch : source.batches) {
            for (const auto& cmd : batch.timed) {
                append(cmd);
            }
        }
    }

    u64 add(mazesoba::side side, u64 price, u64 amount = 1) {
        log.emplace_back(order{{++id}, side, {price}, {amount}});
        return id;
    }
    void cancel(u64 key) { log.emplace_back(cancel_order{{key}}); }

    // Resting inventory beyond even the largest jump. Keep a fixed total
    // capacity while varying the number of prices close to the quotes.
    void background(unsigned n) {
        for (unsigned i = 0; i < n; ++i) {
            const u64 dist = (u64{1} << 28) + rng() % (1 << 22);
            if (rng() & 1) {
                add(buy, center - dist);
            } else {
                add(sell, center + dist);
            }
        }
    }

    void changing(const options& cfg) {
        const auto kind = cfg.workload;
        const bool drift = kind == "drift";
        const bool oscillate = kind == "oscillate";
        const bool packed = kind == "packed";
        const u64 factor = kind == "jump1"              ? 1
                           : kind == "jump10" || packed ? 10
                           : kind == "jump1000"         ? 1000
                                                        : 0;
        if (!drift && !oscillate && !factor) {
            throw std::invalid_argument("unknown window workload");
        }
        const unsigned active = std::min(capacity / 2, drift ? 8192U : oscillate ? 64U : 2048U);
        background(capacity - active);
        std::vector<u64> ids(active);
        const auto post = [&](u64 mid, unsigned lane, bool changed) {
            // At most 512 ticks of age in the drifting cohort. A 280-tick
            // half spread keeps even the oldest quotes uncrossed.
            const bool bid = lane % 2 == 0;
            u64 distance = drift ? 280 + rng() % 1536 : rng() % std::max(1U, width / 8);
            if (!drift && lane < 2) {
                distance = 0;
            }
            // Populate the gap with bids on an upward jump and asks on a
            // downward jump. Each level must be crossed individually.
            if (packed && changed && lane >= 2 && bid == (mid > center)) {
                distance = lane * (factor * width) / active;
            }
            return bid ? add(buy, mid - 1 - distance) : add(sell, mid + distance);
        };
        for (unsigned i = 0; i < active; ++i) {
            ids[i] = post(center, i, false);
        }
        const auto end = log.size() + warmup_batches * batch_size + cfg.ops;
        u64 mid = center;
        const unsigned period = oscillate ? 128 : 16'384;
        unsigned lane = 0, phase = 0;
        for (u64 pair = 0; log.size() < end; ++pair) {
            if (drift) {
                mid = center + pair / 16;
            } else if (pair && pair % period == 0) {
                ++phase;
                if (oscillate) {
                    const auto offset = width / 4 + ((phase % 2) ? width / 32 : 0);
                    mid = (phase / 2) % 2 ? center - offset : center + offset;
                } else {
                    mid = center + (phase % 2) * factor * width;
                }
                // Retire the old quotes before the next band is posted.
                // Count the entire transition in the command stream.
                for (auto live : ids) {
                    cancel(live);
                }
                for (unsigned i = 0; i < active; ++i) {
                    ids[i] = post(mid, i, true);
                }
                lane = 0;
                continue;
            }
            cancel(ids[lane]);
            ids[lane] = post(mid, lane, false);
            lane = (lane + 1) % active;
        }
        log.resize(end);
    }

    // Keep two-sided quotes live while moving up one tick per 32 commands.
    // Each cycle includes a partial maker fill, a sweep and quote repair.
    void sweeps(const options& cfg) {
        background(capacity - 10);
        auto bid = add(buy, center - 1);
        auto ask = add(sell, center + 15);
        const auto end = log.size() + warmup_batches * batch_size + cfg.ops;
        while (log.size() < end) {
            const auto mid = center + (log.size() - (capacity - 8)) / 32;
            const auto next_bid = add(buy, mid - 1);
            const auto next_ask = add(sell, mid + 15);
            cancel(bid);
            cancel(ask);
            bid = next_bid;
            ask = next_ask;
            for (unsigned j = 0; j < 8; ++j) {
                add(sell, mid + j, j == 0 ? 2 : 1);
            }
            add(buy, mid, 1);
            add(buy, mid + 7, 8);
        }
        log.resize(end);
    }
};

} // namespace bench::window
