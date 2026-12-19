# SIMD policies in the order book

**Keep the current policy defaults.** For a large sparse book, try
`simd_search` first and test `masked_shifts` on AVX-512F. For many fills
with grouped IDs, start with `maker_lookup::bucket`. Use `apply_ready` when
the next commands are already available. Keep 128-bit prices contiguous
unless the expected high-word distribution favors split storage.

The [API examples](../README.md#optional-price-and-maker-optimizations)
show how to select each policy. The [implementation plan](simd-optimization-plan.md)
links the five phases to their tests. The
[measured revision](https://github.com/wineway/mazesoba/tree/f07836c7f7c20c9fa5fc30e8599276d6b6bed67a)
includes all four optimizations and the replay checks.
The [complete matrix](simd-results.csv) includes paired trials, tail times,
CPU counters, reserved bytes and digests. The tables below use GCC 15.2 with
`-march=native` on an i7-11700T unless another target is named. See the
[tail-latency caveat](#a-tail-latency-caveat) before comparing million-order
results and the [reproduction commands](#reproduction) to rerun the tests.

## Sparse prices and shifts

Times are ns per command. Rate and wins compare both options enabled with
the current scalar control. The last two columns give control / both in ns.

| Workload | Base | Search | Moves | Both | Rate | Wins | P99 | P99.9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| B+, 100k sparse | 126.57 | 109.51 | 117.28 | 98.62 | +28.3% | 7/7 | 233 / 227 | 704 / 710 |
| B-tree, 100k sparse | 123.79 | 106.79 | 120.86 | 92.41 | +34.0% | 7/7 | 244 / 224 | 705 / 686 |
| B+, 1M sparse | 256.71 | 246.79 | 251.07 | 247.80 | +3.6% | 7/7 | 984 / 972 | 1213 / 1135 |
| B-tree, 1M sparse | 285.23 | 251.54 | 270.04 | 248.10 | +15.0% | 7/7 | 1006 / 986 | 1613 / 1181 |
| B+, 100k mixed | 45.37 | 44.90 | 46.43 | 44.92 | +1.0% | 5/7 | 170 / 158 | 372 / 375 |
| B-tree, 100k mixed | 46.98 | 44.73 | 46.90 | 44.58 | +5.4% | 6/7 | 178 / 167 | 375 / 381 |

In sparse churn at 100,000 orders, branch misses per command fell from
6.40 to 2.37 on B+ and from 6.89 to 2.69 on B-tree. Both won every round.
The B+ ratio of median times gave +28.3% throughput, while the median of
the seven paired changes was +20.1%. The distinction matters on a variable
clock. B+ P99.9 rose 6 ns. For B-tree, isolated post throughput rose 37.7%
while P99.9 rose from 258 to 333 ns.

### Compiler and target sensitivity

Each cell gives B+ / B-tree throughput change against that build's control.
AVX2 only accelerates search in the 64-bit price index. Endpoint removal
already knows the first or last entry and uses ordinary moves.

| Profile | 100k sparse | 1M sparse | 100k mixed | Bid sweep |
|---|---:|---:|---:|---:|
| GCC AVX2 search | +8.1% / +8.1% | -1.1% / +5.4% | -1.8% / +1.4% | -0.9% / -0.1% |
| GCC native search | +15.6% / +15.9% | +4.0% / +13.4% | +1.0% / +5.0% | -1.3% / -1.3% |
| Clang native search | +7.9% / +16.2% | +2.3% / +11.2% | -0.4% / +3.9% | -1.3% / -0.3% |
| GCC native both | +28.3% / +34.0% | +3.6% / +15.0% | +1.0% / +5.4% | -2.9% / -7.3% |
| Clang native both | +20.0% / +29.5% | +4.9% / +13.8% | +3.7% / +3.3% | -3.5% / -5.4% |

With Clang the two options also won all seven sparse 100k trials on both
trees. Bid sweeps slowed down with both compilers. The 8,192-wide
array bypasses the tree for in-range prices. On the all-dense
case the paired medians with both options were +0.5% / +0.3%. Small books
also offer little consistent advantage. On ALLT, GCC native throughput fell
9.7% / 5.4% with both enabled. On UDOW it rose 3.2% / 1.2%, with just four
wins out of seven for either tree.

### Within a price node

The [occupancy sweep](simd-node-results.csv) uses 64 aligned 512-byte nodes
with the actual key offsets, 131,072 queries per trial and one untimed warmup.
Each query selects an existing key or a random 64-bit value with equal
probability. All nonempty occupancies are measured. The table reports
the median of the per-occupancy medians from eight keys through capacity
in ns per query. Each occupancy receives equal weight.

| Target | Keys | Scalar | Compiler count | Selected SIMD | Full stop bit | Full clipped rank |
|---|---:|---:|---:|---:|---:|---:|
| AVX-512F | 31 | 7.547 | 6.858 | 2.079 | 1.956 | 1.911 |
| AVX-512F | 40 | 7.952 | 6.984 | 2.606 | 2.483 | 2.298 |
| AVX2 | 31 | 7.554 | 7.258 | 3.272 | - | - |
| AVX2 | 40 | 7.984 | 8.220 | 4.032 | - | - |

The selected path beat scalar at every tested occupancy from eight upward
on both targets. Below eight it uses the scalar path. With four keys, the
40-key node took 1.96 ns for scalar and 2.81 ns for an unconditional AVX-512
stop-bit scan. Other small occupancies favored full scans in this hot loop.
The cutoff also limits work on small, predictable books. The full clipped
rank loop was competitive here. The [earlier command comparison](simd-tree-research.md#local-search-experiments)
gave the two trees different winners. The integrated AVX-512 path keeps
the stop bit, which needs no live-mask lookup or price sentinel.

## Removing a fully filled maker

This comparison uses grouped IDs without lookahead. Times are ns per command.
The last column gives control / bucket P99.9 in ns. Only the two sweeps
exclude placement from the timer.

| Workload | Base | Slot | Lane | Bucket | Bucket rate | P99.9 |
|---|---:|---:|---:|---:|---:|---:|
| B+, Levels | 57.51 | 55.83 | 54.23 | 53.17 | +8.2% | 431 / 389 |
| B-tree, Levels | 53.36 | 49.88 | 48.21 | 46.33 | +15.2% | 471 / 492 |
| B+, FIFO | 34.47 | 32.86 | 28.00 | 25.83 | +33.4% | 507 / 470 |
| B-tree, FIFO | 32.29 | 32.06 | 27.37 | 25.60 | +26.1% | 376 / 460 |
| B+, Ask sweep | 213.53 | 200.14 | 178.75 | 172.23 | +24.0% | 475 / 368 |
| B-tree, Ask sweep | 209.09 | 190.84 | 174.47 | 162.96 | +28.3% | 437 / 342 |
| B+, Bid sweep | 208.62 | 210.49 | 195.86 | 167.49 | +24.6% | 395 / 339 |
| B-tree, Bid sweep | 167.78 | 144.53 | 117.76 | 117.13 | +43.2% | 337 / 279 |
| B+, Mixed churn | 41.40 | 40.33 | 41.34 | 40.70 | +1.7% | 377 / 387 |
| B-tree, Mixed churn | 41.77 | 39.87 | 40.69 | 40.63 | +2.8% | 390 / 402 |

The three-byte hint was faster than the full ID probe in all seven rounds
of each fill workload. With B-tree, FIFO P99.9 rose from 376 to 460 ns and
multilevel P99.9 rose from 471 to 492 ns. With B+, the one-byte lane hint
raised multilevel P99.9 from 431 to 556 ns. A mixed cancel/post stream
pays the placement cost without any filled makers. The Clang bucket trials
on that stream lost 1.6% / 3.6% throughput for B+ / B-tree.

## Preparing ready commands

These are mixed B+ books. Each row compares ns per command with existing
eight-command prefetch. The other columns include hash preparation.

| IDs | Prefetch | Scalar block | SIMD block | Scalar staggered | SIMD staggered |
|---|---:|---:|---:|---:|---:|
| 100k grouped | 37.03 | 34.43 | 33.89 | 34.81 | 33.10 |
| 1M grouped | 81.03 | 79.71 | 77.91 | 78.76 | 77.74 |
| 100k linear | 42.38 | 39.71 | 37.72 | 40.91 | 39.06 |
| 1M linear | 91.29 | 77.68 | 76.32 | 79.61 | 76.72 |

At one million grouped IDs, changing from scalar to SIMD with the same
schedule added 2.3% throughput for block hints and 1.3% for staggered
hints. The latter reduced P99 from 601 to 598 ns and P99.9 from 868 to
865 ns. At one million linear IDs, scalar block preparation alone gained
17.5% over ordinary prefetch. Attribute only the remaining difference to
switching the hash implementation. On AVX2 with one million grouped IDs,
block preparation took 80.38 ns for scalar and 79.08 ns for SIMD.

## Split 128-bit prices

Throughput changes compare each layout with contiguous 128-bit prices.
The scalar split profile isolates the cost of maintaining two columns.

| Workload | B+ split scalar | B+ split SIMD | B-tree split scalar | B-tree split SIMD |
|---|---:|---:|---:|---:|
| Constant high word | +3.0% | +10.1% | +0.3% | +4.9% |
| Random full width | +1.6% | +2.9% | -1.6% | +2.8% |
| 2,048 high words | -5.2% | -4.9% | -9.8% | -7.4% |
| 8,192 high words | -8.2% | -10.4% | -8.2% | -6.9% |
| Ask sweep | -2.3% | -0.8% | -4.9% | -2.8% |
| Bid sweep | -2.0% | -3.8% | +0.8% | +3.9% |

For both clustered distributions the SIMD split profile lost all seven
rounds on each tree. High-word ties require exact low-word refinement and
updates move both columns. With random full-width keys, throughput improved
slightly but P99.9 rose from 766 to 785 ns on B+ and from 774 to 793 ns on
B-tree. Clang saw +10.8% / +12.2% for random full-width keys but
-3.0% / -1.9% with 8,192 high words. Keep the layout experimental.

## Combining policies

All columns use grouped IDs with prefetch distance eight. Each cell gives
B+ / B-tree throughput change. The last column adds SIMD block preparation
to the combined search, shift and bucket profile.

| Workload | Search and moves | Bucket | Combined | Combined with ready |
|---|---:|---:|---:|---:|
| 100k sparse | +21.4% / +27.9% | -4.2% / -1.9% | +26.8% / +30.2% | +23.8% / +35.9% |
| 100k mixed | +5.1% / +6.5% | +1.2% / +5.0% | +4.5% / +13.6% | +25.4% / +30.7% |
| 1M mixed | +3.8% / +3.5% | +1.5% / +0.6% | +4.3% / +3.5% | +12.6% / +13.2% |
| Levels | +8.1% / +5.1% | +8.0% / +11.0% | +19.8% / +18.5% | +27.5% / +23.1% |
| FIFO | +1.2% / -0.1% | +35.1% / +37.7% | +33.6% / +37.1% | +57.6% / +49.8% |
| Ask sweep | +1.8% / -0.8% | +24.7% / +29.4% | +26.0% / +25.8% | +29.2% / +24.4% |
| Bid sweep | -3.5% / +0.6% | +20.6% / +48.8% | +20.9% / +47.9% | +18.6% / +29.7% |
| ALLT | -5.3% / +1.1% | +4.2% / +3.1% | -2.5% / -1.5% | +27.6% / +21.2% |
| UDOW | -0.4% / -3.9% | +0.8% / +4.7% | +2.4% / -1.9% | +24.3% / +18.8% |

On B+ multilevel lifetimes, the full combination took 42.93 ns per command
versus 54.74 ns for the control. P99.9 fell from 427 to 301 ns. On a B-tree
bid sweep, adding ready preparation to the combined profile raised cost
from 117.70 to 134.23 ns and P99.9 from 298 to 423 ns. For that workload,
the bucket alone gave the best median throughput.

No policy increased a book's reserved bytes at a fixed layout. At 100,000
orders the tree-only 64/64 B+ book reserved 9,595,904 bytes. Changing only
quantity to 128 bits took 10,395,904 bytes. Both 128/64 price layouts used
12,220,672 bytes. Order nodes still occupy 32 or 40 bytes. Price nodes
remain 512 or 768 bytes.

## Effect on existing callers

The scalar 64-bit search skips a sorted group of four by its maximum,
counts smaller keys within the first qualifying group and scans a short
tail. This avoids repeated alignment checks seen in GCC's auto-vectorized
version of the original loop. No public policy switch is needed.

The following paired runs hold the previous benchmark source fixed and
change only the headers. Values are B+ / B-tree throughput changes with
the original template arguments and ordinary single-command calls.

| Build | 100k sparse | 100k mixed | 1M sparse | 128-bit price | Bid sweep |
|---|---:|---:|---:|---:|---:|
| GCC generic | +2.6% / +4.8% | +1.1% / +2.8% | +8.5% / +5.3% | +1.9% / +1.9% | +1.4% / +9.5% |
| GCC native | +17.7% / +11.6% | +8.2% / +5.3% | +10.1% / +8.3% | -4.1% / -2.1% | +1.7% / +11.9% |
| Clang native | +10.1% / +8.6% | +3.9% / +0.9% | +7.0% / +2.5% | -0.9% / +0.5% | +2.2% / -0.4% |

The original and current native GCC B+ builds retired 548.3 and 493.5
instructions per command in the 100k sparse case. The 128-bit price case
keeps its original scalar comparison loop. With native GCC, B+ won only
three rounds and B-tree won four out of seven. Neither tree showed a
consistent improvement on that path.

## A tail-latency caveat

At one million sparse orders some trials had P99 near 1 microsecond and
P99.9 above 9 microseconds. The higher tail occurred in both controls and
optimized builds. It also changed during a single suite. The main CSV
retains every sample, including these slower runs.

An [additional 112 runs](simd-tail-results.csv) interleaved the two GCC
targets on logical CPUs 5 and 6, which are on different physical cores.
The 16 medians for P99.9 ranged from 9,262 to 9,460 ns. At the same time
P99 stayed between 997 and 1,026 ns. A separate diagnostic recorded 715
to 792 commands above 5 microseconds per 524,288 timed commands in six
million-order latency passes, with zero minor page faults during those
passes. That is enough slow samples to move P99.9.

Eight more passes repeated the same B+ input with hardware counters
disabled, alternating cores. Of the 5,487 distinct command positions that
exceeded 5 microseconds, 5,463 did so once and 24 did so twice. No position
exceeded that threshold three times. A separate integer loop with the same
clock also saw occasional delays but had a median P99.9 near 0.30 microseconds.
The [follow-up investigation](million-order-tail.md) attributed 94.4% of
the 9 to 10 microsecond B+ commands in a separate set of runs to stalls
with a demand load outstanding after an L3 miss. Independent loads on a
second core stalled at the same time. These pauses tracked changes in
uncore frequency. Frequency polling itself changed the tail, so measure
production latency on the target machine with separate diagnostic runs.

To repeat the extra test, use the `control` and `search` executables in
`build/gcc-full` and `build/gcc-avx2` from the reproduction below. Run
`--orders=1000000 --ops=524288 --width=0 --hit=0 --perf` with each CPU
and tree. In each of seven rounds, shuffle the four CPU and tree pairs
then the four executables within each pair (Python seed `0x18ee`).
The CSV labels these builds `gcc` and `gcc-v3`. Resource counters
`minflt`, `majflt` and `nivcsw` cover the entire child process.

## Correctness and recovery

The [reference model](../tests/reference.hpp) checks each result, FIFO trade
sequence and logical order state. The policy matrix combines all four integer
width pairs, both tree kinds, hybrid on and off, both ID indexes, and default
or tuned settings. The exhaustive suite checks 15,483 transitions per
configuration, 990,912 in total. Differential tests generate 512,000 commands
across seeded runs, each with four book variants and a cross-policy restart.
Allocation tests lock the supplied memory resource after construction.

The [large replay check](../tests/simd_replay.cpp) independently compares a
tree-only, linear-ID book using individual calls with two grouped books using
`apply_ready`. It checks actual callbacks, best prices and order counts, restores
each candidate halfway through from the scalar book and checks canonical
snapshots and final ID lookups. Including both public traces, each build
checked 38 replay pairs, 21,032,248 commands including setup and warmup, and
6,291,456 fills. It passed under GCC targeting generic x86-64, x86-64-v3
and native, and Clang targeting native.

The eight core tests also passed on AArch64 under QEMU with NEON enabled.
Clang 21 emits NEON shifts and adds for both hash mixing steps when the
shift count is broadcast to both lanes. Native ARM timing remains open.
On x86-64, GCC and Clang built and ran the node and ready tests with
AVX2 without POPCNT, and AVX-512F without VL, BW or DQ.
Linux guard pages check both ends of the key and slot arrays. A separate
boundary run exercised the final group at capacities 6,291,456 and 6,291,457.
Above that threshold the three-byte bucket hint is ignored.

Native AddressSanitizer and UndefinedBehaviorSanitizer passed all eight core
tests with leak detection disabled in the sandbox. Valgrind Memcheck reported
no errors or leaks for node search, ready replay, order book, indices, allocation
and exhaustive tests. The [Lean verification report](lean-storage-verification.md)
covers the [sparse node contracts](semantics.md#sparse-node-refinement) under
explicit lane semantics. Native instruction behavior remains an empirical check.

## How to read the comparisons

[Order book results](simd-results.csv) contain 664 rows from 4,648 process
runs. Each row reports medians of seven trials. The three `runs_*` columns
preserve all seven timings in trial order. Compare profiles **within the
same suite, compiler, target, phase, case, tree and ID policy**.

- `rate_pct` is `100 * (median(control time) / median(profile time) - 1)`.
  `paired_rate_pct` is the median of the seven individual rate changes.
  `wins` counts rounds in which the profile was faster. A positive change
  means more commands per second. The tables use `rate_pct`.
- Times are ns per command. P99 and P99.9 are medians of per-run quantiles
  from a second pass on a fresh book. They include clock overhead. With
  `apply_ready`, preparation is charged to the command that performs it.
  The throughput pass times batches of up to 512 with all hints included.
- CPU counters cover timed throughput batches. Divide `branch_misses` or
  `instructions` by `ops` for a per-command count. `order_bytes` and
  `level_bytes` are per slot. ID, dense, tree and total bytes cover each
  complete reservation. The timings exclude allocation and log parsing.
- The driver checks both passes and the matrix checks all variants and trees
  against the same log. The digest covers results, ordered fills and the
  final canonical order sequence. The current driver mixes fields in order
  to distinguish periodic fills with different prices and swapped IDs.
  The `defaults` suite uses the original driver for both builds and retains
  its old checksum. Compare its digests only within that suite. Unit and
  differential tests compare actual values and sequences directly.

The main matrix ran on 2026-12-19 using logical CPU 5 of an Intel Core
i7-11700T on Linux x86-64 with SMT enabled and the powersave governor.
Frequency and scheduling can vary.
GCC 15.2 and Clang 21.1.8 used `-std=c++26 -O3 -g -DNDEBUG` and the indicated
`-march`. Native enables AVX-512F on this machine. The AVX2 run targets
`x86-64-v3` on the same processor. Its numbers describe that code generation
on this CPU. Remeasure on the deployment hardware, especially for tail latency.

After the [NEON hash refinement](https://github.com/wineway/mazesoba/commit/4fd4462dfef2f81f7d2ba1a86394c3f526f0585e),
we rebuilt the 25 current driver binaries and three historical driver
binaries that use current headers. Each x86 `.text` section matched its
timed executable byte for byte. The other three historical controls use
only the earlier headers.

### Profiles

[One binary per profile](../benchmarks/simd_profiles.hpp) keeps other policies
out of the measured code. Unless a row names another setting, the comparison
uses 64-bit prices and quantities, linear IDs and no prefetch.

| Phase | Control | Alternatives |
|---|---|---|
| defaults | [Previous headers and driver](https://github.com/wineway/mazesoba/tree/ec3953fed546e17bf6e4670fa6eb7779bf6a67e8) | `current` uses that driver with the new headers and all options off |
| nodes | Current scalar search and ordinary shifts | `search` enables vector lower bound, `moves` enables AVX-512 shifts, `both` enables both |
| maker | Grouped IDs and a full ID probe on a fill | `slot`, `lane` and `bucket` select known-maker policies |
| hash | Individual calls with eight-command prefetch | `scalar_*` and `simd_*` prepare eight hashes, with block or staggered prefetch |
| wide | Contiguous 128-bit prices | `split_scalar` separates high and low words, `split` also enables vector column search |
| combined | Grouped IDs and eight-command prefetch | `both` and `bucket` separately, `combined` together, `combined_ready` also uses `simd_block` |

### Inputs

- [Generated workloads](../benchmarks/workload.hpp) warm up with 8,192
  commands. At 100,000 live orders, churn alternates 262,144 cancels and
  posts. Sparse prices use only a tree. Mixed and dense prices land inside
  the 8,192-wide array 90% and 100% of the time. At one million live orders,
  `million` and `large` replay 524,288 commands on sparse and mixed prices.
  The separate post and cancel cases time only one side of the replacement.
- `ask` and `bid` time 65,536 takers. Each fills eight consecutive maker
  levels on the named side. Setup posts 4,096 makers outside each timed batch.
- [Lifetime logs](../benchmarks/simd_matrix.py) include placement. They
  start with 95,904 bids below the traded range, then alternate maker side
  over 96 cycles. Each cycle posts 4,096 orders, then sends 512 takers for
  eight units each. `fifo` uses a single price and `levels` uses 4,096 prices.
  Each log contains 538,272 commands and 393,216 fills.
- The wide `constant` case and sweeps have zero high words. The `random`
  and `ties-*` logs start empty, fill 100,000 slots and replace 131,072
  orders, timing 362,144 commands including the initial posts. High words
  span the full range or a window of 2,048 or 8,192 values around `2^63`.
  The low word is random. `bits` lists price width first.
- [Public order lifetimes](index-performance.md#public-order-lifetimes)
  use capacity 64. Here `trace-1` is ALLT with 11,733 commands and a peak
  of 17 orders. `trace-2` is UDOW with 16,615 commands and a peak of seven.
  Neither contains fills. Their P99.9 samples represent very few commands.
  All trace inputs run from empty without synthetic warmup.

## Reproduction

Use Linux with a C++26 compiler and Python 3.9 or newer. Choose an allowed
logical CPU and a separate scratch directory for each build. Keep timing
runs separate from compilation and other heavy jobs. The
[public trace instructions](index-performance.md#reproduce-the-public-traces)
create `build/ALLT.csv` and `build/UDOW.csv`. Omit both trace arguments to
run only the synthetic cases. In that case also omit the final two paths
from the large replay check. Omit `--perf` if hardware counters are
unavailable. No trace contents are written to the summary.

```sh
cmake --preset native
cmake --build --preset native -j4
ctest --preset native

cpu=5
mkdir -p build/simd-baseline
git archive ec3953f include benchmarks | tar -x -C build/simd-baseline

measure_simd_suite() {
    name="$1"
    shift
    python3 benchmarks/simd_matrix.py --out "build/$name" --cpu="$cpu" \
        --repeat=7 --perf --trace=build/ALLT.csv --trace=build/UDOW.csv \
        "$@" > "build/$name.csv"
}
measure_simd_suite gcc-full --suite=full
measure_simd_suite gcc-avx2 --suite=avx2
measure_simd_suite clang-cross --suite=cross --cxx=clang++-21
measure_simd_suite defaults-native --suite=defaults --baseline=build/simd-baseline
measure_simd_suite defaults-generic --suite=defaults --baseline=build/simd-baseline --arch=x86-64
measure_simd_suite defaults-clang --suite=defaults --baseline=build/simd-baseline --cxx=clang++-21

cmake --build --preset native --target mazesoba_simd_replay
build/native/tests/mazesoba_simd_replay build/gcc-full build/ALLT.csv build/UDOW.csv

taskset -c "$cpu" build/native/mazesoba_node_bench > build/nodes-native.csv
g++ -std=c++26 -O3 -g -DNDEBUG -march=x86-64-v3 -Iinclude \
    benchmarks/node_search.cpp -o build/nodes-avx2
taskset -c "$cpu" build/nodes-avx2 > build/nodes-avx2.csv
```

The matrix builds its profiles, shuffles cases and profiles with seed
`0xB334D` and writes individual trials to `raw.csv` in each scratch directory.
Use `--reuse` only with unchanged binaries, headers, compiler flags and suite.
The checked-in CSV joins the summaries with one header. For the node CSV,
take the median `ns_per_query` by target, capacity, occupancy and method.
The [node benchmark](../benchmarks/node_search.cpp) validates every query
against `std::lower_bound` before accepting a sample.

For a specific deployment, build one profile or select the options directly
in the [book type](../README.md#optional-price-and-maker-optimizations).
Replay representative commands with the intended prefetch distance and
capacity. Compare both latency tails before opting in. To roll back, rebuild
with the original policies and restore the same logical snapshot at the
same committed command position.
