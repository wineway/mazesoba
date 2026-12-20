#include "counters.hpp"
#include "simd_profiles.hpp"
#include "window_reference.hpp"

#include <chrono>
#include <iomanip>
#include <iostream>
#include <numeric>

namespace bench::window {
using clock = std::chrono::steady_clock;
using ns = std::chrono::nanoseconds;
using mazesoba::tracking_options;
using enum mazesoba::window_mode;

struct quantiles {
    u64 p50{}, p99{}, p999{}, p9999{}, worst{};

    static quantiles of(std::vector<u64>& times) {
        if (times.empty()) {
            return {};
        }
        std::ranges::sort(times);
        const auto at = [&](unsigned k) {
            return times[(times.size() * k + 9999) / 10000 - 1];
        };
        return {at(5000), at(9900), at(9990), at(9999), times.back()};
    }
};

std::ostream& operator<<(std::ostream& os, quantiles q) {
    return os << q.p50 << ',' << q.p99 << ',' << q.p999 << ',' << q.p9999 << ',' << q.worst;
}

struct measurement {
    digest result;
    trajectory path;
    u64 elapsed{};
    quantiles total{}, moving{};
    counters::values counts{};
    mazesoba::memory_usage memory{};
    std::size_t object{}, order_slots{};
};

template <class Book>
u64 lower(const Book& book) {
    if constexpr (Book::use_hybrid) {
        return book.window_start().value;
    }
    return 0;
}

// An optional manual owner follows the same sampled midpoint at a
// reduced movement rate. Include observation and maintenance in the timer.
template <unsigned Pace>
struct owner {
    mazesoba::detail::window_tracker<u64, tracking_options{}> tracker;
    unsigned count{};

    void maintain(auto& book) {
        if constexpr (Pace != 0) {
            const auto bid = book.best_bid(), ask = book.best_ask();
            const bool active = tracker.observe(lower(book), book.window_width(),
                                                bid ? bid->value : 0, ask ? ask->value : 0);
            if (++count == Pace) {
                count = 0;
                if (active && book.step_toward({*tracker.target()}).reached) {
                    tracker.stop();
                }
            }
        }
    }

    template <class Book>
    u64 target(const Book& book, u64 start) const {
        if constexpr (Book::window_policy == adaptive) {
            if (const auto t = book.window_target()) {
                return t->value;
            }
        } else if constexpr (Pace != 0) {
            return tracker.target().value_or(start);
        }
        return start;
    }
};

template <class Book, unsigned Pace, bool Latency>
digest replay(const input& data, measurement& m, counters& perf) {
    Book book(
        {data.capacity, {Book::use_hybrid ? data.start : 0}, Book::use_hybrid ? data.width : 0});
    digest result;
    owner<Pace> policy;
    const auto apply = [&](const command& cmd) {
        result.consume(book.apply(cmd, result));
        policy.maintain(book);
    };
    for (std::size_t i = 0; i < data.warm; ++i) {
        apply(data.log[i]);
    }
    result.fills = 0;
    const auto timed = std::span(data.log).subspan(data.warm);
    // This optional control warms only the command stream, never the ID
    // table, book or index. The hint is timed in both passes.
    const auto execute = [&](std::size_t i) {
        if (data.read_ahead && data.read_ahead < timed.size() - i) {
            mazesoba::detail::prefetch_read(&timed[i + data.read_ahead]);
        }
        apply(timed[i]);
    };
    if constexpr (!Latency) {
        m.memory = book.memory();
        m.object = sizeof(Book);
        m.order_slots = book.order_slots();
        perf.begin();
        const auto start = clock::now();
        for (std::size_t i = 0; i < timed.size(); ++i) {
            execute(i);
        }
        const auto end = clock::now();
        perf.end();
        m.elapsed = static_cast<u64>(std::chrono::duration_cast<ns>(end - start).count());
        m.counts = perf.read_group();
    } else {
        auto previous = m.path.initial = lower(book);
        std::vector<u64> samples(timed.size());
        for (std::size_t i = 0; i < timed.size(); ++i) {
            const auto start = clock::now();
            execute(i);
            const auto stop = clock::now();
            samples[i] = static_cast<u64>(std::chrono::duration_cast<ns>(stop - start).count());
            // Read diagnostic state only after the end of the measured command.
            if constexpr (Book::window_policy == adaptive || Pace) {
                const auto current = lower(book);
                m.path.observe(i, previous, current, policy.target(book, current));
                previous = current;
            }
        }
        std::vector<u64> moving;
        moving.reserve(m.path.moves.size());
        for (const auto& move : m.path.moves) {
            moving.push_back(samples[move.command_no]);
        }
        m.moving = quantiles::of(moving);
        m.total = quantiles::of(samples);
    }
    result.live = book.size();
    book.visit_orders([&](const order& o) {
        result.record(o.id.value, static_cast<u64>(o.direction));
        result.record(o.limit.value, o.amount.value);
    });
    return result;
}

template <mazesoba::window_mode Mode, bool Hybrid = true,
          tracking_options Tracking = tracking_options{}, unsigned Pace = 0>
measurement measure(const input& data, bool hardware) {
    using book = mazesoba::order_book<2, 3, u64, u64, Hybrid, mazesoba::tree_kind::bplus,
                                      mazesoba::id_index_kind::linear, mazesoba::tree_options{},
                                      mazesoba::maker_lookup::by_id, profiles::selected.storage,
                                      Mode, Tracking>;
    measurement m;
    counters perf;
    if (hardware) {
        perf.open_group();
    }
    m.result = replay<book, Pace, false>(data, m, perf);
    if (m.result.failed || m.result != replay<book, Pace, true>(data, m, perf)) {
        throw std::runtime_error("rejected command or mismatched timed runs");
    }
    return m;
}

using runner = measurement (*)(const input&, bool);

runner select(std::string_view policy) {
    if (policy == "tree") {
        return measure<fixed, false>;
    }
    if (policy == "fixed") {
        return measure<fixed>;
    }
    if (policy == "manual") {
        return measure<manual>;
    }
    if (policy == "adaptive") {
        return measure<adaptive>;
    }
#ifdef MAZESOBA_WINDOW_TUNING
    if (policy == "sample128") {
        return measure<adaptive, true, tracking_options{128, 3}>;
    }
    if (policy == "confirm8") {
        return measure<adaptive, true, tracking_options{64, 8}>;
    }
#else
    if (policy == "sample8") {
        return measure<adaptive, true, tracking_options{8, 3}>;
    }
    if (policy == "confirm1") {
        return measure<adaptive, true, tracking_options{64, 1}>;
    }
    if (policy == "pace1") {
        return measure<manual, true, tracking_options{}, 1>;
    }
    if (policy == "pace4") {
        return measure<manual, true, tracking_options{}, 4>;
    }
#endif
    throw std::invalid_argument("unknown window policy");
}

void print(const options& cfg, const input& data, std::string_view policy, unsigned round,
           unsigned position, const measurement& m, const coverage& c, const reference& model) {
    const auto& path = m.path;
    std::cout << cfg.cpu << ',' << cfg.workload << ',' << data.capacity << ',' << data.size()
              << ',';
    if (cfg.workload == "churn" || cfg.workload == "cold" || cfg.workload == "one" ||
        cfg.workload == "wide") {
        std::cout << cfg.hit;
    }
    std::cout << ',' << data.width << ',' << data.start << ',' << data.read_ahead << ',' << policy
              << ',' << round << ',' << position << ',' << std::fixed << std::setprecision(3)
              << static_cast<double>(m.elapsed) / static_cast<double>(data.size()) << ','
              << std::setprecision(0)
              << 1e9 * static_cast<double>(data.size()) / static_cast<double>(m.elapsed) << ','
              << m.total << ',' << m.moving << ',' << m.result.fills << ',' << m.result.live << ','
              << m.result.hash << ',' << m.object << ',' << m.memory.total() << ','
              << m.memory.dense_index << ',' << m.memory.sparse_index << ',' << m.order_slots << ','
              << c.accesses << ',' << c.dense << ',' << c.inserts << ',' << c.deletes << ','
              << model.cache_hits << ',' << model.kept_cancels << ',' << model.partial_fills << ','
              << model.kept_fills << ',' << path.initial << ',' << c.start << ','
              << path.moves.size() << ',' << c.entries << ',' << c.exits << ',' << c.both << ','
              << c.jumps << ',' << c.reversals << ',' << c.lag << ',' << c.max_lag << ','
              << c.longest << ',' << c.arrivals << ',' << path.catchup_sum << ','
              << path.catchup_max << ',' << path.retargets << ',' << path.stopped << ','
              << path.pending.has_value();
    for (auto count : m.counts) {
        std::cout << ',';
        if (cfg.perf) {
            std::cout << count;
        }
    }
    std::cout << '\n';
}

void run(options cfg, const std::vector<std::string_view>& policies, unsigned rounds) {
    if (!rounds || policies.empty()) {
        throw std::invalid_argument("no trials");
    }
    cfg.cpu = pin_cpu(cfg.cpu);
    if (cfg.workload == "cold") {
        cfg.hit = 0;
    }
    std::vector<runner> runs;
    for (auto policy : policies) {
        if (std::ranges::count(policies, policy) != 1) {
            throw std::invalid_argument("duplicate window policy");
        }
        runs.push_back(select(policy));
    }
    const input data(cfg);
    std::vector<unsigned> sequence(policies.size());
    std::iota(sequence.begin(), sequence.end(), 0U);
    std::mt19937 rng(449855);
    std::vector<trajectory> paths(policies.size());
    std::vector<coverage> metrics;
    reference model;
    digest expected;
    std::cout
        << "cpu,workload,orders,ops,hot_pct,width,start,input_prefetch,policy,round,position,"
           "ns_per_op,ops_per_s,"
           "p50,p99,p999,p9999,max,move_p50,move_p99,move_p999,move_p9999,move_max,"
           "fills,live,digest,book_bytes,total_bytes,dense_bytes,tree_bytes,order_slots,"
           "accesses,dense,tree_inserts,tree_deletes,cache_hits,kept_cancels,"
           "partial_fills,kept_fills,"
           "initial,final,moves,entered,left,both,jumps,reversals,lag_sum,lag_max,longest,arrivals,"
           "catchup_sum,catchup_max,retargets,stopped,pending,"
           "cycles,instructions,cache_references,cache_misses,branches,branch_misses\n";
    for (unsigned trial = 0; trial < rounds; ++trial) {
        const auto round = trial + 1;
        if (round % 2 == 1) {
            std::shuffle(sequence.begin(), sequence.end(), rng);
        } else {
            std::ranges::reverse(sequence);
        }
        std::vector<measurement> results(policies.size());
        for (auto i : sequence) {
            results[i] = runs[i](data, cfg.perf);
        }
        if (round == 1) {
            for (auto i : sequence) {
                paths[i] = results[i].path;
            }
            for (std::size_t i = 0; i < policies.size(); ++i) {
                metrics.push_back(
                    {paths[i].initial, policies[i] == "tree" ? 0 : data.width, paths[i]});
            }
            expected = model.replay(data, metrics);
        }
        unsigned position = 0;
        for (auto i : sequence) {
            if (results[i].result != expected || results[i].path != paths[i]) {
                throw std::runtime_error("window and map replay diverged");
            }
            print(cfg, data, policies[i], round, ++position, results[i], metrics[i], model);
        }
        std::cout.flush();
    }
}
} // namespace bench::window

int main(int argc, char** argv) {
    try {
        bench::options cfg;
        unsigned rounds = 1;
        std::vector<std::string_view> policies{"tree", "fixed", "manual", "adaptive"};
        for (int i = 1; i < argc; ++i) {
            std::string_view field(argv[i]);
            auto number = [&] {
                const auto n = bench::scaled_integer<bench::u64>(field.substr(field.find('=') + 1));
                if (n > std::numeric_limits<unsigned>::max()) {
                    throw std::invalid_argument("bad count");
                }
                return static_cast<unsigned>(n);
            };
            if (field == "--perf") {
                cfg.perf = true;
            } else if (field.starts_with("--cpu=")) {
                const auto cpu = number();
                if (cpu > std::numeric_limits<int>::max()) {
                    throw std::invalid_argument("bad CPU");
                }
                cfg.cpu = static_cast<int>(cpu);
            } else if (field.starts_with("--orders=")) {
                cfg.orders = number();
            } else if (field.starts_with("--width=")) {
                cfg.width = number();
            } else if (field.starts_with("--ops=")) {
                cfg.ops = number();
            } else if (field.starts_with("--hit=")) {
                cfg.hit = number();
            } else if (field.starts_with("--input-prefetch=")) {
                cfg.prefetch = number();
            } else if (field.starts_with("--workload=")) {
                cfg.workload = field.substr(11);
            } else if (field.starts_with("--rounds=")) {
                rounds = number();
            } else if (field.starts_with("--trace=")) {
                cfg.trace_path = field.substr(8);
                if (cfg.trace_path.empty()) {
                    throw std::invalid_argument("empty trace path");
                }
            } else if (field.starts_with("--start=")) {
                cfg.dense_start = field.substr(8);
                if (cfg.dense_start.empty()) {
                    throw std::invalid_argument("empty start");
                }
            } else if (field.starts_with("--policies=")) {
                policies.clear();
                field.remove_prefix(11);
                if (field.ends_with(',')) {
                    throw std::invalid_argument("empty policy");
                }
                while (!field.empty()) {
                    const auto comma = field.find(',');
                    policies.push_back(field.substr(0, comma));
                    if (comma == field.npos) {
                        break;
                    }
                    field.remove_prefix(comma + 1);
                }
            } else {
                throw std::invalid_argument("unknown argument");
            }
        }
        if (!cfg.trace_path.empty()) {
            cfg.workload = "trace";
        } else if (!cfg.dense_start.empty()) {
            throw std::invalid_argument("--start needs --trace");
        }
        bench::window::run(cfg, policies, rounds);
    } catch (const std::exception& error) {
        std::cerr << "window: " << error.what() << '\n';
        return 1;
    }
}
