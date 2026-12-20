#include "counters.hpp"
#include "digest.hpp"
#include "simd_profiles.hpp"
#include "workload.hpp"

#include <algorithm>
#include <charconv>
#include <chrono>
#include <iomanip>
#include <iostream>
#include <span>
#include <stdexcept>
#include <string>

namespace bench {

using clock = std::chrono::steady_clock;
using ns = std::chrono::nanoseconds;

struct measurements {
    mazesoba::memory_usage memory{};
    std::uint32_t order_slots{};
    ns elapsed{};
    std::vector<std::int64_t> latency;
    counters events;
};

template <bool Latency, class Book>
void apply_batch(Book& book, const std::vector<typename Book::command>& batch, const options& cfg,
                 digest& result, measurements& m) {
    if constexpr (profiles::selected.ready) {
        // Charge preparation to the first command that performs it. The
        // second pass times one command through its result callback.
        clock::time_point start;
        if constexpr (Latency) {
            start = clock::now();
        }
        const auto on_result = [&](const auto& out) noexcept {
            result.consume(out);
            if constexpr (Latency) {
                const auto stop = clock::now();
                m.latency.push_back(std::chrono::duration_cast<ns>(stop - start).count());
                start = clock::now();
            }
        };
        // Keep the timer batch fixed while varying the available backlog.
        std::span ready(batch);
        while (!ready.empty()) {
            const auto n = std::min<std::size_t>(ready.size(), cfg.ready_span);
            book.template apply_ready<profiles::selected.hash, profiles::selected.hints>(
                ready.first(n), on_result, result);
            ready = ready.subspan(n);
        }
        return;
    }
    const auto lookahead = cfg.prefetch;
    for (std::size_t i = 0; i < batch.size(); ++i) {
        clock::time_point start;
        if constexpr (Latency) {
            start = clock::now();
        }
        if (lookahead && i + lookahead < batch.size()) {
            book.prefetch(batch[i + lookahead]);
        }
        result.consume(book.apply(batch[i], result));
        if constexpr (Latency) {
            const auto stop = clock::now();
            m.latency.push_back(std::chrono::duration_cast<ns>(stop - start).count());
        }
    }
}

template <class Book, bool Latency>
digest replay(const options& cfg, const trace<Book>& input, measurements& m) {
    using price = typename Book::price_rep;
    const price start_price = cfg.trace_path.empty() ? (cfg.width ? center - cfg.width / 2 : 0)
                                                     : scaled_integer<price>(cfg.dense_start);
    Book book({cfg.orders, {start_price}, cfg.width, cfg.order_slots.value_or(0)});
    m.memory = book.memory();
    m.order_slots = book.order_slots();
    digest result;
    for (const auto& order : input.initial) {
        result.consume(book.apply(order));
    }
    for (std::size_t i = 0; i < input.batches.size(); ++i) {
        const auto& b = input.batches[i];
        for (const auto& cmd : b.setup) {
            result.consume(book.apply(cmd, result));
        }
        if (i < input.warmup) {
            apply_batch<false>(book, b.timed, cfg, result, m);
        } else if constexpr (Latency) {
            apply_batch<true>(book, b.timed, cfg, result, m);
        } else {
            m.events.begin();
            const auto start = clock::now();
            apply_batch<false>(book, b.timed, cfg, result, m);
            m.elapsed += std::chrono::duration_cast<ns>(clock::now() - start);
            m.events.end();
        }
        for (const auto& cmd : b.cleanup) {
            result.consume(book.apply(cmd, result));
        }
        if (result.failed && !cfg.trace_path.empty()) {
            throw std::runtime_error("rejected command in trace batch starting at line " +
                                     std::to_string(i * batch_size + 1));
        }
    }
    const u64 per = fills_per_command(cfg.workload);
    result.live = book.size();
    if (result.failed ||
        (cfg.trace_path.empty() && (result.fills != per * input.batches.size() * batch_size ||
                                    result.live != input.initial.size()))) {
        throw std::runtime_error("inconsistent benchmark workload");
    }
    result.fills -= per * input.warmup * batch_size;
    // Check all residual IDs, prices and FIFO positions, outside the timer.
    book.visit_orders([&](const auto& entry) {
        result.record(entry.id.value, static_cast<u64>(entry.direction));
        result.record(fold(entry.limit.value), fold(entry.amount.value));
    });
    return result;
}

template <class Book>
void run(const options& cfg) {
    const trace<Book> input(cfg);
    measurements m;
    m.latency.resize(input.timed_ops);
    m.latency.clear();
    if (cfg.perf) {
        m.events.open_group();
    }
    const auto throughput = replay<Book, false>(cfg, input, m);
    const auto events = m.events.read_group();
    if (replay<Book, true>(cfg, input, m) != throughput || m.latency.size() != input.timed_ops) {
        throw std::runtime_error("throughput and latency runs diverged");
    }
    auto percentile = [&](std::size_t per_mille) {
        const auto rank = (m.latency.size() * per_mille + 999) / 1000 - 1;
        auto pos = m.latency.begin() + static_cast<std::ptrdiff_t>(rank);
        std::nth_element(m.latency.begin(), pos, m.latency.end());
        return *pos;
    };
    const double cost =
        static_cast<double>(m.elapsed.count()) / static_cast<double>(input.timed_ops);
    constexpr auto tree = Book::sparse_tree == mazesoba::tree_kind::bplus ? "bplus" : "btree";
    constexpr auto ids = Book::id_policy == mazesoba::id_index_kind::linear ? "linear" : "grouped";
    std::cout << "cpu,bits,workload,orders,ops,hot_pct,tree,hybrid,width,prefetch,ids,maker,start,"
                 "ns_per_op,ops_per_s,p50_ns,p99_ns,"
                 "p999_ns,order_bytes,level_bytes,id_bytes,dense_bytes,tree_bytes,total_bytes,"
                 "cycles,instructions,cache_references,cache_misses,branches,branch_misses,"
                 "fills,live,digest,profile,order_pool_bytes,order_slots,ready_span\n"
              << cfg.cpu << ',' << cfg.bits << ',' << cfg.workload << ',' << cfg.orders << ','
              << input.timed_ops << ','
              << (cfg.trace_path.empty() && !fifo_workload(cfg.workload) ? std::to_string(cfg.hit)
                                                                         : "")
              << ',' << tree << ',' << (Book::use_hybrid ? "on" : "off") << ',' << cfg.width << ','
              << cfg.prefetch << ',' << ids << ',' << cfg.maker << ',' << cfg.dense_start << ','
              << std::fixed << std::setprecision(3) << cost << ',' << std::setprecision(0)
              << 1e9 / cost << ',' << percentile(500) << ',' << percentile(990) << ','
              << percentile(999) << ',' << Book::order_node_bytes << ','
              << m.memory.levels / cfg.orders << ',' << m.memory.id_index << ','
              << m.memory.dense_index << ',' << m.memory.sparse_index << ',' << m.memory.total();
    for (const auto count : events) {
        std::cout << ',';
        if (cfg.perf) {
            std::cout << count;
        }
    }
    constexpr auto profile = Book::storage_policy == mazesoba::order_storage::shared_blocks
                                 ? profiles::shared_blocks.name
                                 : profiles::selected.name;
    std::cout << ',' << throughput.fills << ',' << throughput.live << ',' << throughput.hash << ','
              << profile << ',' << m.memory.orders << ',' << m.order_slots << ',';
    if constexpr (profiles::selected.ready) {
        std::cout << cfg.ready_span;
    }
    std::cout << '\n';
}

template <class Price, class Quantity, mazesoba::tree_kind Tree, mazesoba::id_index_kind Ids,
          mazesoba::order_storage Storage>
void select_hybrid(const options& cfg) {
    if (cfg.hybrid == "on" || (cfg.hybrid == "auto" && cfg.width != 0)) {
        run<mazesoba::order_book<2, 3, Price, Quantity, true, Tree, Ids, profiles::selected.nodes,
                                 profiles::selected.maker, Storage>>(cfg);
    } else {
        run<mazesoba::order_book<2, 3, Price, Quantity, false, Tree, Ids, profiles::selected.nodes,
                                 profiles::selected.maker, Storage>>(cfg);
    }
}

template <class Price, class Quantity, mazesoba::tree_kind Tree, mazesoba::id_index_kind Ids>
void select_index(const options& cfg) {
    if constexpr (profiles::select_pool) {
        if (cfg.order_slots.has_value()) {
            return select_hybrid<Price, Quantity, Tree, Ids,
                                 mazesoba::order_storage::shared_blocks>(cfg);
        }
    }
    select_hybrid<Price, Quantity, Tree, Ids, profiles::selected.storage>(cfg);
}

template <class Price, class Quantity, mazesoba::id_index_kind Ids>
void select_tree(const options& cfg) {
    if (cfg.tree == "bplus") {
        select_index<Price, Quantity, mazesoba::tree_kind::bplus, Ids>(cfg);
    } else if (cfg.tree == "btree") {
        select_index<Price, Quantity, mazesoba::tree_kind::btree, Ids>(cfg);
    } else {
        throw std::invalid_argument("invalid --tree");
    }
}

template <class Price, class Quantity>
void select_ids(const options& cfg) {
    if (cfg.ids == "linear") {
        if constexpr (profiles::selected.maker == mazesoba::maker_lookup::by_id) {
            select_tree<Price, Quantity, mazesoba::id_index_kind::linear>(cfg);
        } else {
            throw std::invalid_argument("maker location profiles require --ids=grouped");
        }
    } else if (cfg.ids == "grouped") {
        select_tree<Price, Quantity, mazesoba::id_index_kind::grouped>(cfg);
    } else {
        throw std::invalid_argument("invalid --ids");
    }
}

unsigned parse_number(std::string_view value) {
    unsigned n{};
    auto end = value.data() + value.size();
    const auto [pos, ec] = std::from_chars(value.data(), end, n);
    if (pos != end || ec != std::errc{}) {
        throw std::invalid_argument("expected unsigned integer");
    }
    return n;
}

int main_impl(int argc, char** argv) {
    options cfg;
    bool explicit_width = false;
    bool generated = false;
    for (int i = 1; i < argc; ++i) {
        const std::string_view arg(argv[i]);
        const auto eq = arg.find('=');
        const auto name = arg.substr(0, eq);
        const auto value = arg.substr(eq + 1);
        if (arg == "--help") {
            std::cout
                << "mazesoba_bench [--cpu=N] [--perf] [--orders=N] [--live=N] [--ops=N] "
                   "[--order-slots=N] [--width=N] "
                   "[--tree=bplus|btree] [--hybrid=auto|on|off] [--prefetch=0..511] "
                   "[--ids=linear|grouped] "
                   "[--hit=0..100] [--bits=64/64|64/128|128/64|128/128] "
                   "[--workload=churn|post|cancel|partial|fill|sweep|fifo|fifo-churn] "
                   "[--maker=ask|bid]\n"
                   "The default driver uses flat storage unless --order-slots=N selects shared "
                   "blocks. Zero requests ceil(2.5 * orders) slots, capped at UINT32_MAX.\n"
                   "Use --trace=FILE [--start=N] in place of generator options.\n"
                   "Ready profiles accept --ready-span=1..512 (default 512).\n";
            return 0;
        } else if (arg == "--perf") {
            cfg.perf = true;
        } else if (eq == arg.npos || value.empty()) {
            throw std::invalid_argument("expected --option=value");
        } else if (name == "--orders") {
            cfg.orders = parse_number(value);
        } else if (name == "--order-slots") {
            cfg.order_slots = parse_number(value);
        } else if (name == "--live") {
            cfg.live = parse_number(value);
            generated = true;
        } else if (name == "--ops") {
            cfg.ops = parse_number(value);
            generated = true;
        } else if (name == "--hit") {
            cfg.hit = parse_number(value);
            generated = true;
        } else if (name == "--trace") {
            cfg.trace_path = value;
        } else if (name == "--start") {
            cfg.dense_start = value;
        } else if (name == "--maker") {
            cfg.maker = value;
            generated = true;
        } else if (name == "--prefetch") {
            cfg.prefetch = parse_number(value);
            if (cfg.prefetch >= batch_size) {
                throw std::invalid_argument("prefetch distance must be smaller than the batch");
            }
        } else if (name == "--ready-span") {
            cfg.ready_span = parse_number(value);
            if (!profiles::selected.ready || !cfg.ready_span || cfg.ready_span > batch_size) {
                throw std::invalid_argument("--ready-span requires a ready profile and 1..512");
            }
        } else if (name == "--width") {
            cfg.width = parse_number(value);
            explicit_width = true;
        } else if (name == "--tree") {
            cfg.tree = value;
        } else if (name == "--ids") {
            cfg.ids = value;
        } else if (name == "--hybrid") {
            cfg.hybrid = value;
        } else if (name == "--workload") {
            cfg.workload = value;
            generated = true;
        } else if (name == "--bits") {
            cfg.bits = value;
        } else if (name == "--cpu") {
            const auto cpu = parse_number(value);
            if (cpu > 65535) {
                throw std::invalid_argument("invalid CPU index");
            }
            cfg.cpu = static_cast<int>(cpu);
        } else {
            throw std::invalid_argument("unknown option");
        }
    }
    if (cfg.hybrid == "off") {
        if (explicit_width && cfg.width) {
            throw std::invalid_argument("--hybrid=off requires --width=0");
        }
        cfg.width = 0;
    } else if (cfg.hybrid != "on" && cfg.hybrid != "auto") {
        throw std::invalid_argument("invalid --hybrid");
    }
    if (!cfg.trace_path.empty()) {
        if (generated || !cfg.orders) {
            throw std::invalid_argument(
                "traces require positive capacity and no generator options");
        }
        cfg.workload = "trace";
        if (!explicit_width) {
            cfg.width = 0;
        }
        if (cfg.dense_start.empty()) {
            cfg.dense_start = "0";
        } else if (!cfg.width) {
            throw std::invalid_argument("--start requires a nonempty dense range");
        }
    } else {
        if (!cfg.dense_start.empty()) {
            throw std::invalid_argument("--start requires --trace");
        }
        const auto live = cfg.live.value_or(cfg.orders);
        if (live < batch_size * sweep_size || live > cfg.orders) {
            throw std::invalid_argument("need 4096 <= live <= orders");
        }
        if (cfg.ops == 0 || cfg.ops % batch_size || cfg.hit > 100 || cfg.width > center * 2) {
            throw std::invalid_argument(
                "need a positive multiple of 512 ops, 0..100 hit and width <= 2^31");
        }
        if (fills_per_command(cfg.workload)) {
            if (cfg.maker.empty()) {
                cfg.maker = "ask";
            } else if (cfg.maker != "ask" && cfg.maker != "bid") {
                throw std::invalid_argument("invalid --maker");
            }
        } else if (!cfg.maker.empty() || (cfg.workload != "churn" && cfg.workload != "post" &&
                                          cfg.workload != "cancel")) {
            throw std::invalid_argument("unknown workload or inapplicable --maker");
        }
    }

    constexpr auto distance = mazesoba::detail::is_staged(profiles::selected.hints) ? 16U : 8U;
    if (profiles::selected.ready && cfg.prefetch != distance) {
        throw std::invalid_argument("this ready profile requires --prefetch=" +
                                    std::to_string(distance));
    }
    if (profiles::selected.nodes.split_prices && !cfg.bits.starts_with("128/")) {
        throw std::invalid_argument("split profiles require a 128-bit price");
    }
    cfg.cpu = pin_cpu(cfg.cpu);
    using u128 = mazesoba::uint128_t;
    if (cfg.bits == "64/64") {
        select_ids<u64, u64>(cfg);
    } else if (cfg.bits == "64/128") {
        select_ids<u64, u128>(cfg);
    } else if (cfg.bits == "128/64") {
        select_ids<u128, u64>(cfg);
    } else if (cfg.bits == "128/128") {
        select_ids<u128, u128>(cfg);
    } else {
        throw std::invalid_argument("invalid --bits");
    }
    return 0;
}

} // namespace bench

int main(int argc, char** argv) {
    try {
        return bench::main_impl(argc, argv);
    } catch (const std::exception& ex) {
        std::cerr << ex.what() << '\n';
        return 1;
    }
}
