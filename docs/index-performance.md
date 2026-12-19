# Choosing an ID index and prefetch distance

**Keep the default linear ID table for an uncharacterized workload.** On
both small public traces it had the lowest median time with prefetch disabled.
For a million active orders with a backlog, try the grouped index with eight
commands of lookahead. It delivered 47.2% more throughput and reduced P99 from
748 to 600 ns in this test. Issue hints only for commands already available.

Use the [optimization plan](index-optimization-plan.md) for the design and
[semantics](semantics.md) for the invariants. The [order book results](index-results.csv)
measure complete commands. The [container results](container-index-results.csv)
isolate ID replacement and best-price removal.

## Order book results

### Cancels and posts

Each timed operation is one command. Rate changes compare against linear
probing without hints at the same live count. Both indexes reserved 2 MiB at
100,000 orders and 16 MiB at one million.

| Live orders | ID index | Lookahead | ns/command | P99 ns | P99.9 ns | Rate change |
|---:|---|---:|---:|---:|---:|---:|
| 100,000 | Linear | 0 | 46.541 | 168 | 383 | baseline |
| 100,000 | Linear | 8 | 42.573 | 156 | 393 | +9.3% |
| 100,000 | Grouped | 0 | 38.485 | 150 | 419 | +20.9% |
| 100,000 | Grouped | 8 | 36.409 | 142 | 427 | +27.8% |
| 1,000,000 | Linear | 0 | 119.691 | 748 | 1,063 | baseline |
| 1,000,000 | Linear | 8 | 93.418 | 651 | 942 | +28.1% |
| 1,000,000 | Grouped | 0 | 121.250 | 759 | 1,046 | -1.3% |
| 1,000,000 | Grouped | 8 | 81.292 | 600 | 885 | +47.2% |

At 100,000 orders, grouping improved throughput and P99 while increasing
P99.9. At one million, grouping without hints beat the baseline in only two
of seven paired trials. With eight commands of lookahead it won all seven.
The CSV includes distances 2, 4 and 16. The best distance depends on the
workload and the cost of independent work between the hint and the lookup.

### Removing the best level

The following paired test isolates the first implementation phase. Each command
consumes eight consecutive asks. Both builds use the same baseline driver and
linear ID index. The optimized price path won all seven trials in each row.

| Sparse tree | Dense width | Before ns | After ns | Rate change |
|---|---:|---:|---:|---:|
| B+ tree | 0 | 389.733 | 335.870 | +16.0% |
| B+ tree | 4,096 | 354.020 | 311.911 | +13.5% |
| B+ tree | 8,192 | 321.710 | 277.093 | +16.1% |
| B-tree | 0 | 374.681 | 327.755 | +14.3% |
| B-tree | 4,096 | 353.377 | 309.112 | +14.3% |
| B-tree | 8,192 | 319.303 | 276.818 | +15.3% |

The current driver also compares ID layouts on both sides with the optimized
price path enabled. With no prefetch, grouping increased sweep throughput by
51.9% to 72.9% over linear probing across both trees and all three widths.
Lookahead offered little additional benefit for these sweeps. A hint for a
future taker ID does not prefetch the eight resting orders.

### Public order lifetimes

The following two premarket samples have a 64-order capacity, a tree-only
B+ index and zero executions. Times are in ns per command. The last two
columns use eight commands of lookahead.

| Trace | Adds | Deletes | Peak live | Final live | Linear | Grouped | Linear + 8 | Grouped + 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1. UDOW | 8,309 | 8,306 | 7 | 3 | 19.482 | 21.681 | 21.611 | 23.009 |
| 2. ALLT | 5,869 | 5,864 | 17 | 5 | 13.772 | 15.630 | 15.237 | 18.258 |

The samples preserve displayed order IDs, sides, prices, quantities and
feed order. The [extraction procedure](#reproduce-the-public-traces) omits
idle time. At this scale both ID indexes occupy 1 KiB. Only about 12 to
17 observations per trial lie in the slowest 0.1% of commands. Treat the
extreme percentiles as indicative. Use a longer production log when sizing
for a particular instrument.

## How to replay an order log

`mazesoba_bench` reads one instrument from an empty book. Supply a CSV file with
no header and one command per line. Prices and quantities are already scaled
positive integers. Each ID is an unsigned 64-bit integer, including zero.

| Record | Operation |
|---|---|
| `B,id,price,quantity` | Submit a GTC buy |
| `S,id,price,quantity` | Submit a GTC sell |
| `C,id` | Cancel the entire remaining order |

```sh
cmake --preset release
cmake --build --preset release
ctest --preset release
printf 'S,1,10000,5\nB,2,10000,7\nC,2\n' > build/orders.csv
build/release/mazesoba_bench --trace=build/orders.csv --orders=100000 \
  --bits=64/128 --tree=bplus --start=9900 --width=201 --ids=grouped --prefetch=8
```

Here the buy fills five units and rests two. The cancellation empties the book.
The CSV output should have `ops=3`, `fills=1` and `live=0`. The benchmark
rejects malformed fields, integer overflow and rejected commands. Input parsing,
construction and final book traversal run outside the timer. Read all rows in
order, including the short last batch. A trace has no artificial warmup or
prefill. The default trace width is zero. Select `--start` and `--width` for a
dense interval. `--orders` is the live capacity. The log itself can be longer.

## Container measurements

Each replacement removes a random active ID and inserts a new one. At 100,000
sequential IDs, both native tables reserved 2 MiB. Both performed zero allocations
after construction. The external maps below used `reserve(100000)`. The CSV
also includes doubled reserve requests and scrambled keys.

| Index | ns/replacement | P99 ns | P99.9 ns | Allocation calls |
|---|---:|---:|---:|---:|
| Linear | 35.15 | 98 | 126 | 0 |
| Grouped | 20.48 | 64 | 112 | 0 |
| Boost unordered_flat_map | 21.57 | 78 | 152 | 5 |
| Abseil flat_hash_map | 49.24 | 88 | 117 | 0 |
| Folly F14FastMap | 24.43 | 73 | 102 | 0 |

At one million sequential IDs the same operation took 87.72 ns with linear
probing and 94.27 ns with grouped probing. This operation includes no hints.
The two native tables each reserved 16 MiB.

The price test starts with 100,000 distinct sparse levels and removes the
lowest 4,096 one at a time. Both native trees now remove the known minimum.
External maps erase their first iterator. Entries are times per level in ns.

| Index | 64-bit price | 128-bit price |
|---|---:|---:|
| B+ tree | 12.83 | 13.58 |
| B-tree | 10.71 | 16.29 |
| Abseil btree_map | 13.86 | 16.65 |
| Boost map | 24.94 | 29.96 |
| Boost flat_map | 30,939 | 61,979 |
| Folly sorted_vector_map | 45,902 | 63,871 |

## Measurement protocol

The tests ran on 2026-12-19 on Linux x86-64, on logical CPU 5 of an Intel Core i7-11700T,
with GCC 15.2, C++26 and SMT enabled. CPU frequency and OS scheduling can
vary. Values are medians from seven trials. The script shuffles the cases
and the variants within each case. Each variant receives the same deterministic
input. The throughput pass times batches of up to 512 commands. The latency
pass recreates the book and measures individual commands including clock
overhead. Both passes check the resulting digest. The benchmark does no IO
during matching. Counters in the order book CSV are totals across timed
batches. Counters in the container CSV are per operation.

The order book used 64-bit prices and quantities, `-O3 -DNDEBUG -g`, and the
Release preset. Synthetic workloads warm up with 8,192 commands. Churn uses
524,288 timed commands, alternating cancels and posts with 90% of prices inside
the 8,192-wide array. A sweep uses 131,072 timed commands with eight maker
orders at consecutive levels per command. Each batch starts with 4,096 such
maker levels. Width zero selects a tree only. Width 4,096 puts half those
levels in the array and half in a tree. Width 8,192 puts all of them in the
array. Maker placement and cleanup happen outside the timed batch. A deep
FIFO queue can require fewer level deletions for the same number of fills.

The container tests use `-march=native` and the toolchain and dependencies
listed in the [container comparison](containers.md#reproduce). These results
cover the exact version, allocator and input conditions of each run.

The correctness suite ran with GCC 15 and Clang 21 on x86-64. It also ran
under QEMU using Clang 21 AArch64 binaries for the NEON path. All performance
measurements use native x86-64 execution. AddressSanitizer and
UndefinedBehaviorSanitizer covered the core tests. LeakSanitizer was disabled
in the sandbox. Valgrind reported no memory errors or leaks for the order book,
index, allocation and exhaustive tests.

### Reproduce the public traces

Use the first 32 MiB of the [January 30, 2019 Nasdaq sample](https://emi.nasdaq.com/ITCH/Nasdaq%20ITCH/).
The [ITCH 5.0 specification](https://www.nasdaqtrader.com/content/technicalsupport/specifications/dataproducts/NQTVITCHspecification.pdf)
defines the stock directory, add and delete messages. The extractor pins the
prefix by SHA-256 and stops at the last complete record. It resolves symbols
through the stock directory and checks ID lifetimes and uncrossed prices.
It rejects symbols with visible executions, replacements or partial cancellations.
Only the two chosen symbols' visible additions and full deletions enter the replay.
A visible add becomes a resting GTC order in scaled price units. ITCH does
not supply the original time-in-force or client submissions. Neither trace
represents a large book or a fill-heavy workload.

```sh
curl --fail --location --range 0-33554431 --max-filesize 33554432 \
  'https://emi.nasdaq.com/ITCH/Nasdaq%20ITCH/01302019.NASDAQ_ITCH50.gz' \
  --output build/itch-prefix.gz
for symbol in UDOW ALLT; do
  python3 benchmarks/itch_sample.py build/itch-prefix.gz --symbol="$symbol" > "build/$symbol.csv"
done
```

### Run the paired comparisons

The optional `--price-pair` compares the same baseline benchmark source
compiled with two different sets of headers. The original driver measures an
ask sweep. It has its own digest implementation. Compare its before and after
rows directly. The current driver covers both sides, more ID policies and
per-command prefetching. Each policy suffix is the lookahead distance within
the ready batch. Zero disables prefetch.

```sh
mkdir -p build/before build/after
git archive d122856 include benchmarks | tar -x -C build/before
git archive 2442443 include | tar -x -C build/after
for version in before after; do
  g++ -std=c++26 -O3 -g -DNDEBUG -I"build/$version/include" \
    build/before/benchmarks/order_book.cpp -o "build/$version/book"
done
python3 benchmarks/index_matrix.py --cpu=5 --repeat=7 --perf \
  --price-pair build/before/book build/after/book \
  --trace=build/UDOW.csv --trace=build/ALLT.csv > build/index-results.csv
```

Choose an available CPU. Omit `--perf` on hosts that restrict hardware
counters. Omit `--price-pair` to benchmark the current build alone.
Repeat `--trace` for additional input files and set `--trace-orders` to their
required capacity. The CSV numbers traces in argument order. Paths and
individual orders stay out of the output.

With the optional container benchmark built, reproduce the second CSV as follows.

```sh
exe=build/containers/benchmarks/containers/mazesoba_container_bench
for suite in id price; do
  "$exe" --cpu=5 --trials=7 --perf --suite="$suite" > "build/$suite-raw.csv"
done
{ cat build/id-raw.csv; tail -n +2 build/price-raw.csv; } |
  python3 benchmarks/containers/summarize.py --trials=7 |
  awk -F, 'NR == 1 || ($2 == "id" && $8 == "replace") || ($2 == "price" && $8 == "drain")' \
  > build/container-index-results.csv
```
