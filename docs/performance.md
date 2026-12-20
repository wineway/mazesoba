# B+ tree, B-tree, and hybrid index performance

These measurements describe the [d122856 baseline](https://github.com/wineway/mazesoba/tree/d122856d813b89b593b311f335ff0a0353e73e10)
before the [best-price, prefetch and grouped-ID changes](index-performance.md).
The historical runs and the current benchmark both use a flat order pool by
default. The benchmark also defaults to linear IDs and zero prefetch distance.

The [container comparison](containers.md) measures individual indexes against
Boost, Abseil and Folly. The measurements below cover the native order book
and its two tree implementations.

## Choosing an index

The synthetic churn benchmark covered three capacities, five hot price probabilities, and
four combinations of price and quantity widths. In 55 of the 60 paired tree-only tests,
the B+ tree delivered higher throughput. The median of `B+ tree throughput / B-tree
throughput - 1` across pairs was **+2.1%**. The B+ tree also reserved less memory, so
it remains the default. For consecutive fills at the best price, the B-tree had a lower
mean time per command on this machine. If sweeps are common, compare both average time
and tail latency for that workload.

When prices cluster in a stable range, evaluate the array and bitmaps first. With 100,000
orders, 64-bit prices and quantities, and a 90% probability of a hot price, a dense width
of 8192 raised throughput by **46.8%** for the B+ tree and **52.1%** for the B-tree.
Median throughput differed by only 0.4% between the two hybrid indexes. The faster tree
varied across the seven runs, so this difference alone gives little reason to switch trees.

## Comparison conditions

Both implementations use a preallocated contiguous node pool, 32-bit slot indexes,
64-byte alignment, and linear search within each node. They split nodes on descent and
repair underflow on the way back up after deletion. Each side caches its best price.
Both trees also retain the indexes of their leftmost and rightmost leaves.

For a given price width, both trees use the same number of bytes per node. When an order
rests at the current best price on its side, both implementations reuse the cached level
slot directly. The following differences apply when the book accesses the tree.

| Feature | [B+ tree](../include/mazesoba/detail/bplus_tree.hpp) | [B-tree](../include/mazesoba/detail/btree.hpp) |
|---|---|---|
| Internal nodes | Each child's maximum price and node index | Actual prices, level slots, and child indexes |
| Existing price | Follow separator keys down to a leaf | Return early on an internal key match |
| Level deletion | Update subtree maxima in ancestors | Replace a deleted internal key with its predecessor |
| Ordered traversal | Scan the doubly linked leaves | Traverse the whole tree in order or in reverse order |
| 64-bit prices, 512 B per node | Up to 40 entries | Up to 31 keys and 32 children |
| 128-bit prices, 768 B per node | Up to 36 entries | Up to 31 keys and 32 children |

The B-tree uses a uniform node layout. Even leaves reserve space for the child array.
In the B+ tree, the key and slot arrays serve different purposes in internal nodes and
leaves. Each implementation reserves memory according to its own [worst-case occupancy
bound](semantics.md). These results apply to the implementations in this project.
Rebenchmark after changing node sizes or layouts.

## Local measurements

The tests ran on 2026-12-19 on an Intel Core i7-11700T under Linux x86-64, using GCC 15.2,
CMake 4.2.3, and `-O3 -DNDEBUG -g`. The process ran on logical CPU 5 with the powersave
governor. SMT was enabled and the core was shared with the OS.

Each of the 350 order book configurations ran seven times with 131,072 timed commands
per run. Each pass shuffled the cases and ran the two trees back to back in random order.
Identical command streams produced matching digests of fills and final book contents.

The [order book CSV](benchmark-results.csv) records the median of each column and the
seven individual times in `runs_ns_per_op` for paired comparisons. The [tree CSV](tree-results.csv)
records each individual run. The tables below report medians. Throughput is in millions
of commands per second. Times and latencies are in nanoseconds. Batch timings and
per-command latency percentiles come from separate runs.

### Compile-time switch and reserved memory

This churn workload uses 100,000 live orders, 64-bit prices and quantities, and a 90% hot
price probability. An empty range means `UseHybrid=true` with width zero. Total reserved
memory includes both the order and price level pools, the ID hash table, and the price index.

| Index | ns/command | Million commands/s | P99 (ns) | P99.9 (ns) | Tree pool (B) | Total reserved (B) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| B+ tree only | 66.395 | 15.06 | 181 | 405 | 2698752 | 9595904 |
| B-tree only | 68.516 | 14.60 | 168 | 295 | 3415040 | 10312192 |
| Empty range + B+ tree | 69.517 | 14.38 | 172 | 303 | 2701824 | 9598976 |
| Empty range + B-tree | 69.765 | 14.33 | 171 | 313 | 3416064 | 10313216 |
| Width 8192 + B+ tree | 45.243 | 22.10 | 175 | 398 | 2701824 | 9633840 |
| Width 8192 + B-tree | 45.053 | 22.20 | 174 | 377 | 3416064 | 10348080 |

Compared with an empty range, compiling out the hybrid index saved about 22 machine
instructions per command for the B+ tree. Throughput rose 4.7% for the B+ tree and 1.8%
for the B-tree. On this build, the order book object shrank from 480 B to 240 B for both
tree types. The totals above exclude the object itself.

At width 8192, the array and both bitmaps require 34,864 B. The hybrid configuration
also reserves space for extra roots because it has two additional trees.

### Matching operations

The same 100,000-order workload uses 64-bit prices and quantities and a 90% hot price
probability. The table reports nanoseconds per command. Each sweep produces eight fills.
The hybrid indexes use width 8192.

| Workload | B+ tree only | B-tree only | Hybrid B+ tree | Hybrid B-tree |
| --- | ---: | ---: | ---: | ---: |
| Churn | 66.395 | 68.516 | 45.243 | 45.053 |
| Post | 76.915 | 81.981 | 38.352 | 38.025 |
| Cancel | 50.893 | 51.037 | 52.387 | 51.189 |
| Partial fill | 17.827 | 17.685 | 17.740 | 18.150 |
| Full fill | 57.098 | 54.850 | 45.852 | 46.724 |
| Eight-level sweep | 384.905 | 373.760 | 318.145 | 317.478 |

A cancellation first accesses the ID index and the doubly linked queue. Only removing
the last order at a level updates the price index. A partial fill reduces the quantity
at the head of the queue without updating either tree.

A sweep repeatedly removes the best price, which gives a different access pattern from
random deletions. The tree-only B-tree had a lower mean time per sweep in six of seven
runs. Its P99.9 was 1,711 ns, compared with 753 ns for the B+ tree. With the hybrid
index, this sweep workload stays entirely within the dense range.

### Tail latency follow-up

The [follow-up CSV](tail-results.csv) includes P99.9 for each of 11 runs with 524,288
commands per run. Each cell below lists the B+ tree result first and the B-tree result
second.

For tree-only churn, the B+ tree had a lower mean time per command in all 11 runs.
The B-tree had a lower P99.9 in nine runs. For tree-only sweeps, the B-tree had a lower
mean time in all 11 runs, but the P99.9 ranking reversed between the two experiments.
Sweep tail latency varied too much to identify a consistent winner.

| Workload | Mode | ns/command | P99 (ns) | P99.9 (ns) |
| --- | --- | ---: | ---: | ---: |
| Churn | Tree only | 65.955 / 67.763 | 174 / 171 | 393 / 308 |
| Churn | Width 8192 | 44.835 / 45.243 | 172 / 172 | 388 / 385 |
| Eight-level sweep | Tree only | 397.277 / 379.211 | 539 / 523 | 2043 / 1886 |
| Eight-level sweep | Width 8192 | 319.511 / 318.641 | 447 / 447 | 937 / 1558 |

### Live order count and price distribution

The table shows churn throughput in millions of commands per second with 64-bit prices
and quantities. Both hybrid indexes use width 8192.

| Live orders | Hot price probability | B+ tree only | B-tree only | Hybrid B+ tree | Hybrid B-tree |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 10,000 | 0% | 10.93 | 10.65 | 10.69 | 10.52 |
| 10,000 | 90% | 14.24 | 14.07 | 24.13 | 24.30 |
| 100,000 | 0% | 7.73 | 7.57 | 7.55 | 7.46 |
| 100,000 | 50% | 10.13 | 9.89 | 12.12 | 11.74 |
| 100,000 | 90% | 15.06 | 14.60 | 22.10 | 22.20 |
| 100,000 | 99% | 16.88 | 16.40 | 26.07 | 26.76 |
| 100,000 | 100% | 16.85 | 16.85 | 27.08 | 27.23 |
| 1,000,000 | 0% | 3.46 | 3.36 | 3.41 | 3.28 |
| 1,000,000 | 90% | 7.06 | 6.98 | 8.50 | 8.31 |

Use `UseHybrid=false` when there is no stable dense region. If historical data is available,
choose the start and width from the observed price distribution. For example, with 100,000
orders and a 90% hot price probability, increasing the hybrid B+ tree width from 4096 to
8192 reduced time per command from 58.116 to 45.243 ns. A width of 2,105,344 covered all
prices in the workload and reduced the time to 41.981 ns. This increased total reserved
memory from 9.63 MB to 18.56 MB and P99.9 from 398 to 597 ns.

### Standalone price trees

The workload size counts distinct price levels. Any number of orders at the same price
occupies one level. The node count measures the nodes in use after building the tree
in random order. All timings are in nanoseconds per level. Both `find` and
`get_or_insert` access existing prices in random order.

| Price bits | Price levels | Index | Nodes | Insert | Find | Get or insert | Ordered scan | Delete |
| ---: | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 64 | 10,000 | B+ tree | 374 | 49.114 | 49.066 | 46.065 | 0.534 | 48.280 |
| 64 | 10,000 | B-tree | 467 | 52.869 | 48.719 | 48.049 | 1.501 | 56.326 |
| 64 | 100,000 | B+ tree | 3735 | 67.641 | 68.722 | 65.807 | 0.881 | 69.782 |
| 64 | 100,000 | B-tree | 4703 | 71.220 | 70.427 | 69.998 | 1.494 | 78.114 |
| 64 | 1,000,000 | B+ tree | 37070 | 92.331 | 111.659 | 112.323 | 2.516 | 99.353 |
| 64 | 1,000,000 | B-tree | 46836 | 101.907 | 127.499 | 128.174 | 4.068 | 121.827 |
| 128 | 10,000 | B+ tree | 414 | 51.872 | 46.333 | 45.104 | 0.570 | 53.782 |
| 128 | 10,000 | B-tree | 467 | 61.927 | 50.504 | 51.110 | 1.466 | 56.879 |
| 128 | 100,000 | B+ tree | 4132 | 71.581 | 69.245 | 71.986 | 0.923 | 72.326 |
| 128 | 100,000 | B-tree | 4703 | 81.189 | 70.963 | 76.878 | 1.558 | 75.594 |
| 128 | 1,000,000 | B+ tree | 41547 | 119.078 | 157.711 | 160.640 | 3.423 | 139.265 |
| 128 | 1,000,000 | B-tree | 46836 | 133.096 | 159.899 | 169.247 | 4.728 | 140.240 |

A B-tree lookup can finish at an internal key. In these tests, the B+ tree used fewer
nodes after the random build and had lower random insertion and deletion times in all
six comparisons. Both trees can split full nodes on descent during `get_or_insert`, so
even a hit can change the node count. The `after_hits` column records the count after
this phase.

The B+ tree benefited from scanning linked leaves. Exporting a snapshot also requires
walking queues, reading orders, and encoding the output. The scan rate measures only
the price index traversal and output of level slots.

### Integer widths and hardware counters

These results use the hybrid B+ tree with 100,000 orders, a 90% hot price probability,
and width 8192. All four churn workloads use values that fit in 64 bits. The standalone
tree benchmarks and correctness tests also cover prices with a nonzero upper 64-bit word.

| Price / quantity bits | Order node (B) | Level node (B) | Total reserved (B) | ns/command | P99 (ns) |
| --- | ---: | ---: | ---: | ---: | ---: |
| 64/64 | 32 | 16 | 9633840 | 45.243 | 175 |
| 64/128 | 40 | 16 | 10433840 | 45.883 | 171 |
| 128/64 | 32 | 24 | 12260144 | 47.645 | 176 |
| 128/128 | 40 | 24 | 13060144 | 49.811 | 180 |

Using 128 bits for both fields increased time per command by about 10.1% and reserved
memory by about 35.6%. Orders at the same price share one level slot. The pools store
128-bit fields as two 64-bit words and use `std::bit_cast` to read and write them.

The following user-space hardware counters are normalized per command for churn with
100,000 orders, 64-bit prices and quantities, and a 90% hot price probability. The
precise meaning of cache events depends on the CPU.

| Event | B+ tree only | B-tree only | Hybrid B+ tree | Hybrid B-tree |
| --- | ---: | ---: | ---: | ---: |
| cycles | 288.96 | 296.66 | 197.09 | 195.55 |
| instructions | 353.18 | 355.83 | 245.98 | 245.51 |
| cache-references | 16.00 | 16.28 | 13.12 | 13.34 |
| cache-misses | 0.58 | 0.55 | 0.54 | 0.52 |
| branches | 75.80 | 73.81 | 37.76 | 37.57 |
| branch-misses | 3.97 | 4.28 | 2.45 | 2.48 |

Both hybrid indexes executed roughly half as many branches as their tree-only counterparts
and had fewer branch mispredictions per command. With one million orders and a 0% hot
price probability, the tree-only B+ tree and B-tree executed 0.55 and 0.53 instructions
per cycle, respectively. Cache misses accounted for 43% and 45% of the corresponding
reference counts. Both P99.9 values exceeded 9 microseconds. A
[follow-up on the million-order tail](million-order-tail.md) measured long stalls on
loads that missed L3 and observed simultaneous delays on another physical core.
Repeat the tests on the target server with a representative command distribution.

## Reproduce the benchmarks

```sh
cmake --preset release
cmake --build --preset release
ctest --preset release
for tree in bplus btree; do
    ./build/release/mazesoba_bench --cpu=5 --perf --orders=100000 --ops=131072 \
        --workload=churn --bits=64/64 --hit=90 --tree="$tree" --hybrid=off
done
python3 benchmarks/matrix.py --cpu=5 --perf --repeat=7 > build/matrix.csv
python3 benchmarks/matrix.py --cpu=5 --perf --tail --repeat=11 --ops=524288 > build/tail.csv
taskset -c 5 ./build/release/mazesoba_tree_bench > build/tree.csv
```

Replace 5 with a CPU available to the process. On Linux a standalone run defaults to the
CPU where it starts. The `--perf` option uses a group of Linux user-space hardware
counters. The events must be available without multiplexing. Omit `--perf` if these
events are unavailable. The corresponding CSV columns will be empty. The benchmark
uses the C++ standard library and the matrix script uses the Python 3 standard library.
Run `mazesoba_bench --help` for options.

### Order book inputs and timing

- `--orders` sets the maximum live order count. Generated workloads target this many
  live orders by default. Set `--live` between 4096 and `--orders` to reduce the population
  while keeping the same indexes. The timed command count, `--ops`, must be a positive
  multiple of 512. Each run warms up with 8192 commands from the chosen workload.
  The generator uses the fixed seed `0x6d617a65` and prepares the command stream in advance.
- The ordinary driver uses a flat pool with one slot per possible live order.
  Supplying `--order-slots` selects [shared blocks](order-blocks.md).
  Use `--order-slots=0` for `ceil(2.5 * orders)` slots capped at `2^32 - 1`, or
  give a budget between `--orders` and `2^32 - 1`. The CSV reports `control` or
  `shared_blocks` in `profile` and the effective slot count in `order_slots`.
  Named builds from the SIMD matrix keep their compiled storage policy.
- `--hit` is the percentage probability that a passive order draws a price uniformly from
  the central 8192 integer prices. Other orders draw from the outer range of `2^20` prices
  on their side. The array width `--width` defaults to 8192 and the range is centered on
  `2^30`. Only at width 8192 does the hot price probability directly give the expected
  fraction of passive prices inside the array. Changing the width leaves the input stream
  unchanged.
- `--tree=bplus|btree` defaults to the B+ tree. With `--hybrid=auto`, the benchmark selects
  a compiled specialization based on the width. Width zero selects `UseHybrid=false`.
  The `--hybrid=off` option also selects a tree-only book and requires the width to be zero
  or omitted. Use `--hybrid=on --width=0` to measure the hybrid logic with an empty range.
  The benchmark selects the index before timing, so commands incur no runtime dispatch
  between index types.
- The throughput pass times batches of 512 `book::command` values using `steady_clock`.
  Each batch includes command dispatch, matching, and a lightweight result digest.
  The latency pass rebuilds the book from the same inputs, times individual commands, and
  reports nearest-rank P50, P99, and P99.9. It retains clock overhead and all outliers.
  Both passes check fill counts, command results, and the digest of the final FIFO book.
  Timings exclude snapshots, logging, networking, and scheduling.
- Hardware counters run only during throughput batches. They include clock reads at batch
  boundaries and exclude setup and cleanup commands. Divide the CSV totals by `ops` to get
  counts per command. The memory columns `order_bytes` and `level_bytes` give sizes per
  node. `order_pool_bytes` includes order storage metadata and padding. The remaining
  memory columns give the bytes reserved by each index and the book as a whole.

| Workload | Timed operations |
|---|---|
| `churn` | Cancel a random live order and immediately post a replacement. Each counts as one command. |
| `post` | Cancel 512 orders, then time only the 512 replacement orders. |
| `cancel` | Time 512 random cancellations, then replace the orders. |
| `partial` | Fill one unit of the same 513-unit ask 512 times, then cancel its remainder. |
| `fill` | Post one unit at each of 512 consecutive ask prices. Each of 512 buys consumes one level. |
| `sweep` | Post one unit at each of 4096 consecutive ask prices. Each of 512 buys consumes eight levels. |
| `fifo` | Interleave eight rounds of makers across prices. Each taker consumes eight orders at one price. |
| `fifo-churn` | Run `fifo` after replacing every initial maker once in random cancellation order before warm-up. |

The `partial`, `fill` and `sweep` workloads place the remaining bids at lower prices before
the first batch. Before each batch, they reach the target population with asks starting
at the center. At width 8192, all these asks lie in the dense range. With
`--workload=sweep --width=4104`, the command that crosses the upper boundary in each batch
consumes four dense and four sparse levels.

Use `--maker=bid` for the other direction. The FIFO workloads ignore `--hit` and
replenish behind the remaining levels outside the timer. The
[order block study](order-blocks.md) compares both FIFO workloads with random
cancellations and explains `--order-slots` for the shared block profile.

### Standalone tree inputs and timing

[`mazesoba_tree_bench`](../benchmarks/tree.cpp) bypasses the order pool, ID table, FIFO
queues, and dense index. Each case has one warm-up run and seven measured runs. Each run
uses new random permutations, gives both trees the same inputs, and alternates which tree
runs first. For both 64-bit and 128-bit prices, the highest 32 bits vary with the level
and the lowest 32 bits encode the expected slot.

Each run builds an empty tree by inserting all levels in random order, then measures
random `find` hits, random `get_or_insert` hits, ordered scans in both directions into
a preallocated buffer, and random deletion of all levels. Insertion and lookup timings
include slot validation. The benchmark checks every scan result after timing the scan.
It visits one million levels in each direction and divides the combined time by the
total number of visits.

The book uses `get_or_insert` when posting requires a sparse price lookup. Order ID
queries use the hash table. The `find` measurement isolates read-only point lookups
in the tree.
