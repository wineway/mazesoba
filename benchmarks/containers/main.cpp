#include "runner.hpp"

#include <charconv>
#include <iomanip>
#include <iostream>
#include <sstream>

namespace bench::containers {

group::group(settings& cfg, std::string_view family, unsigned bits, unsigned live, unsigned width,
             std::string_view input)
    : cfg_(cfg) {
    std::ostringstream label;
    label << cfg.cpu << ',' << cfg.trial << ',' << family << ',' << bits << ',' << live << ','
          << width << ',' << input;
    label_ = label.str();
}

void replay::print(std::string_view label, std::string_view implementation) {
    for (auto& r : results_) {
        check(r.start > 0 && r.peak >= std::max(r.start, r.finish));
        if (implementation.starts_with("mazesoba.")) {
            check(!r.calls && r.start == r.finish);
        }
        auto& samples = r.latency;
        std::sort(samples.begin(), samples.end());
        const auto slow = samples.end() - std::upper_bound(samples.begin(), samples.end(), 100'000);
        auto percentile = [&](std::size_t permille) {
            return samples[(samples.size() * permille + 999) / 1000 - 1];
        };
        std::cout << label << ',' << implementation << ',' << r.operation << ',' << r.count << ','
                  << r.units << ',' << r.ns << ',' << percentile(500) << ',' << percentile(990)
                  << ',' << percentile(999) << ',' << samples.back() << ',' << slow << ','
                  << r.start << ',' << r.finish << ',' << r.peak << ',' << r.calls;
        for (const auto value : r.events) {
            std::cout << ',';
            if (cfg_.perf) {
                std::cout << static_cast<double>(value) / (static_cast<double>(r.count) * r.units);
            }
        }
        std::cout << '\n';
    }
}

int run(int argc, char** argv) {
    settings cfg;
    int trials = 7;
    std::string_view suite = "all";
    for (int i = 1; i < argc; ++i) {
        const std::string_view arg(argv[i]);
        if (arg == "--help") {
            std::cout << "mazesoba_container_bench [--cpu=N] [--perf] [--trials=N] [--quick] "
                         "[--suite=all|id|price|bitmap|pool]\n";
            return 0;
        } else if (arg == "--quick") {
            cfg.quick = true;
        } else if (arg == "--perf") {
            cfg.perf = true;
        } else if (arg.starts_with("--suite=")) {
            suite = arg.substr(8);
        } else if (arg.starts_with("--trials=") || arg.starts_with("--cpu=")) {
            auto& value = arg.starts_with("--cpu=") ? cfg.cpu : trials;
            const auto end = arg.data() + arg.size();
            const auto [p, ec] = std::from_chars(arg.data() + arg.find('=') + 1, end, value);
            if (ec != std::errc{} || p != end || value < 0 || trials == 0) {
                throw std::invalid_argument("invalid CPU or trial count");
            }
        } else {
            throw std::invalid_argument("unknown option");
        }
    }
    if (cfg.quick) {
        trials = 1;
    }
    cfg.cpu = pin_cpu(cfg.cpu);
    std::cout
        << std::fixed << std::setprecision(4)
        << "cpu,trial,family,bits,live,width,input,implementation,operation,count,units,"
           "ns_per_unit,p50_ns,p99_ns,p999_ns,max_ns,over_100us,start_bytes,end_bytes,peak_bytes,"
           "allocations,cycles,instructions,cache_refs,cache_misses,branches,branch_misses\n";
    for (int trial = 1; trial <= trials; ++trial) {
        cfg.trial = static_cast<unsigned>(trial);
        bool found = false;
        auto execute = [&](std::string_view name, unsigned seed, auto fn) {
            if (suite == "all" || suite == name) {
                found = true;
                cfg.rng.seed(0x6d617a65ULL + seed * 1000 + cfg.trial);
                fn(cfg);
            }
        };
        execute("id", 1, ids);
        execute("price", 2, prices);
        execute("bitmap", 3, bitmaps);
        execute("pool", 4, pools);
        if (!found) {
            throw std::invalid_argument("unknown suite");
        }
        std::cerr << "completed trial " << trial << '/' << trials << '\n';
    }
    return 0;
}
} // namespace bench::containers

int main(int argc, char** argv) {
    try {
        return bench::containers::run(argc, argv);
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
