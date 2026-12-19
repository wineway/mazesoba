#pragma once

#include "trace.hpp"

#include <mazesoba/order_book.hpp>

#include <algorithm>
#include <cstdint>
#include <numeric>
#include <random>
#include <string_view>
#include <vector>

namespace bench {

using u64 = std::uint64_t;
inline constexpr u64 center = u64{1} << 30;
inline constexpr unsigned batch_size = 512;
inline constexpr unsigned warmup_batches = 16;
inline constexpr unsigned sweep_size = 8;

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
    unsigned ops = 131072;
    unsigned hit = 90;
    unsigned width = 8192;
    unsigned prefetch = 0;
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
        const bool trading = kind == "sweep" || kind == "partial" || kind == "fill";
        const auto maker = cfg.maker == "bid" ? buy : sell;
        const auto taker = maker == buy ? sell : buy;
        const unsigned makers =
            kind == "sweep" ? batch_size * sweep_size : (kind == "partial" ? 1 : batch_size);
        const unsigned prefill = trading ? cfg.orders - makers : cfg.orders;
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
};

template <class Book>
using trace = generated_trace<typename Book::command, typename Book::limit_order>;

} // namespace bench
