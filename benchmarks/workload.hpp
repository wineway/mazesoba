#pragma once

#include "trace.hpp"

#include <mazesoba/order_book.hpp>

#include <algorithm>
#include <cstdint>
#include <numeric>
#include <optional>
#include <random>
#include <stdexcept>
#include <string_view>
#include <vector>

namespace bench {

using u64 = std::uint64_t;
inline constexpr u64 center = u64{1} << 30;
inline constexpr unsigned batch_size = 512;
inline constexpr unsigned warmup_batches = 16;
inline constexpr unsigned sweep_size = 8;

inline bool fifo_workload(std::string_view kind) {
    return kind == "fifo" || kind == "fifo-churn";
}

inline unsigned fills_per_command(std::string_view kind) {
    if (kind == "sweep" || fifo_workload(kind)) {
        return sweep_size;
    }
    return kind == "partial" || kind == "fill" ? 1 : 0;
}

struct options {
    std::string_view workload = "churn";
    std::string_view bits = "64/64";
    std::string_view tree = "bplus";
    std::string_view hybrid = "auto";
    std::string_view ids = "linear";
    std::string_view maker;
    std::string_view trace_path;
    std::string_view dense_start;
    unsigned orders = 100000;
    // In the ordinary driver an explicit zero requests the automatic shared budget.
    std::optional<unsigned> order_slots;
    std::optional<unsigned> live;
    unsigned ops = 131072;
    unsigned hit = 90;
    unsigned width = 8192;
    unsigned prefetch = 0;
    unsigned ready_span = batch_size;
    int cpu = -1;
    bool perf = false;
};

template <class command, class limit>
struct generated_trace {
    struct batch {
        std::vector<command> setup, timed, cleanup;
    };
    std::vector<limit> initial;
    std::vector<batch> batches;
    std::size_t timed_ops;
    unsigned warmup = warmup_batches;

    explicit generated_trace(const options& cfg) : timed_ops(cfg.ops) {
        if (!cfg.trace_path.empty()) {
            warmup = 0;
            timed_ops = read_trace<limit>(cfg.trace_path, [&](command cmd) {
                if (batches.empty() || batches.back().timed.size() == batch_size) {
                    batches.emplace_back().timed.reserve(batch_size);
                }
                batches.back().timed.push_back(cmd);
            });
            return;
        }
        using enum mazesoba::side;
        const auto kind = cfg.workload;
        const bool trading = fills_per_command(kind) != 0;
        const auto maker = cfg.maker == "bid" ? buy : sell;
        const auto taker = maker == buy ? sell : buy;
        if (fifo_workload(kind)) {
            generate_fifo(cfg, maker, taker);
            return;
        }
        const unsigned makers =
            kind == "sweep" ? batch_size * sweep_size : (kind == "partial" ? 1 : batch_size);
        const unsigned live_orders = cfg.live.value_or(cfg.orders);
        const unsigned prefill = trading ? live_orders - makers : live_orders;
        std::mt19937_64 rng(0x6d617a65);
        u64 next_id = 1;
        auto passive = [&]() -> limit {
            const auto side = trading ? taker : ((rng() & 1) ? buy : sell);
            // The source distribution does not depend on index width.
            const auto hot = rng() % 100 < cfg.hit;
            const u64 distance = hot ? rng() % 4096 : 4096 + rng() % 1048576;
            const auto price = side == buy ? center - 1 - distance : center + distance;
            return {{next_id++}, side, {price}, {1}};
        };
        initial.reserve(prefill);
        std::vector<mazesoba::order_id> live;
        live.reserve(prefill);
        for (unsigned i = 0; i < prefill; ++i) {
            initial.push_back(passive());
            live.push_back(initial.back().id);
        }
        std::vector<unsigned> permutation(prefill);
        std::iota(permutation.begin(), permutation.end(), 0U);
        auto cursor = prefill;
        batches.resize(warmup_batches + cfg.ops / batch_size);
        for (auto& b : batches) {
            b.timed.reserve(batch_size);
            if (trading) {
                b.setup.reserve(makers);
                const u64 size = kind == "partial" ? batch_size + 1 : 1;
                const auto id = next_id;
                for (unsigned j = 0; j < makers; ++j) {
                    const auto price = maker == buy ? center - 1 - j : center + j;
                    b.setup.emplace_back(limit{{next_id++}, maker, {price}, {size}});
                }
                const u64 take = kind == "sweep" ? sweep_size : 1;
                const auto price = maker == buy ? center - 1 - makers : center + makers;
                for (unsigned j = 0; j < batch_size; ++j) {
                    b.timed.emplace_back(limit{{next_id++}, taker, {price}, {take}});
                }
                if (kind == "partial") {
                    b.cleanup.emplace_back(mazesoba::cancel_order{{id}});
                }
            } else {
                const bool interleave = kind == "churn";
                const auto count = interleave ? batch_size / 2 : batch_size;
                if (prefill - cursor < count) {
                    std::shuffle(permutation.begin(), permutation.end(), rng);
                    cursor = 0;
                }
                auto& cancels = kind == "post" ? b.setup : b.timed;
                auto& posts = kind == "cancel" ? b.cleanup : b.timed;
                for (unsigned j = 0; j < count; ++j) {
                    const auto slot = permutation[cursor++];
                    cancels.emplace_back(mazesoba::cancel_order{live[slot]});
                    const auto order = passive();
                    posts.emplace_back(order);
                    live[slot] = order.id;
                }
            }
        }
    }

private:
    // Interleave arrivals across the entire maker side. Each timed command
    // consumes eight makers at one price. Refill behind all remaining levels.
    void generate_fifo(const options& cfg, mazesoba::side maker, mazesoba::side taker) {
        const unsigned live_orders = cfg.live.value_or(cfg.orders);
        const auto levels = live_orders / sweep_size;
        if (u64{levels} + warmup * batch_size + cfg.ops >= center) {
            throw std::invalid_argument("too many price levels for the FIFO workload");
        }
        std::mt19937_64 rng(0x6d617a65);
        u64 next_id = 1;
        u64 distance = 0;
        std::vector<unsigned> sequence;
        auto add_levels = [&](auto& out, unsigned count) {
            sequence.resize(count);
            std::iota(sequence.begin(), sequence.end(), 0U);
            for (unsigned i = 0; i < sweep_size; ++i) {
                std::shuffle(sequence.begin(), sequence.end(), rng);
                for (auto offset : sequence) {
                    const auto price = maker == mazesoba::side::buy ? center - 1 - distance - offset
                                                                    : center + distance + offset;
                    out.emplace_back(limit{{next_id++}, maker, {price}, {1}});
                }
            }
            distance += count;
        };
        initial.reserve(live_orders);
        add_levels(initial, levels);
        while (initial.size() < live_orders) {
            const auto price = taker == mazesoba::side::buy ? center - 1 : center;
            initial.push_back(limit{{next_id++}, taker, {price}, {1}});
        }
        batches.resize(warmup + cfg.ops / batch_size);
        if (cfg.workload == "fifo-churn") {
            // Replace the entire maker side in random cancellation order.
            // Keep the same arrival prices and restore eight orders per level.
            sequence.resize(levels * sweep_size);
            std::iota(sequence.begin(), sequence.end(), 0U);
            std::shuffle(sequence.begin(), sequence.end(), rng);
            auto& setup = batches.front().setup;
            setup.reserve(2 * sequence.size());
            for (std::size_t i = 0; i < sequence.size(); ++i) {
                setup.emplace_back(mazesoba::cancel_order{initial[sequence[i]].id});
                setup.emplace_back(limit{{next_id++}, maker, initial[i].limit, {1}});
            }
        }
        const auto cross = taker == mazesoba::side::buy ? 2 * center : 1;
        for (auto& b : batches) {
            b.timed.reserve(batch_size);
            for (unsigned i = 0; i < batch_size; ++i) {
                b.timed.emplace_back(limit{{next_id++}, taker, {cross}, {sweep_size}});
            }
            b.cleanup.reserve(batch_size * sweep_size);
            add_levels(b.cleanup, batch_size);
        }
    }
};

template <class Book>
using trace = generated_trace<typename Book::command, typename Book::limit_order>;

} // namespace bench
