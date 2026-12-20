# Eight-order blocks at a price level

**Shared blocks are the default.** For a maximum of one million live orders,
the book reserves 2.5 million usable order slots. This budget covered the peak
block count during a [longer replay](#sizing-for-a-longer-run) with 90% hot
prices. Other distributions can exhaust the spare blocks. The pool then
borrows vacant lanes across prices, preserving the full live order limit.

The timings below describe the original shared implementation at `e439d0e`.
See the [fast path comparison](order-block-fast-path-plan.md) for updated
cancellation, posting and matching measurements.

With one million orders on this machine, the default book reserved 133.59 MiB.
Compared with the flat pool it processed 49.0% more same-price takers per
second after turnover. Random cancellation throughput fell 10.4% and alternating
cancel and post throughput fell 6.5%. For cancellation-heavy traffic or a tight
memory limit, compare `order_storage::flat` against the default on your own log.

The [storage options](../README.md#order-storage) change allocation within the
order pool. They keep the same order IDs, FIFO links, price levels and indexes.
Each block starts on a 64-byte boundary. Eight orders occupy 256 bytes with
64-bit quantities or 320 bytes with 128-bit quantities. A free mask costs one
byte per block. The shared policy also tracks partially filled blocks in a
hierarchical bitmap. All three policies reserve their storage at construction.

## Throughput and latency

The table gives median **ns per command** over seven runs. A same-price taker
consumes eight unit orders at one price. A sweep consumes one order at each
of eight prices. The table uses ask makers and a tree-only B+ book. See the
[full CSV](order-block-results.csv) for bid makers, a hybrid book, less
concentrated prices, per-run timings and counter totals.

| Workload | Flat | Shared 1M slots | Shared 2M | Shared 2.5M (default) | Shared 8M | Exclusive 8M |
|---|---:|---:|---:|---:|---:|---:|
| Same price | 1,205.9 | 759.5 | 746.8 | 757.8 | 757.3 | 732.5 |
| Same price after turnover | 1,197.2 | 1,115.3 | 809.5 | 802.8 | 800.3 | 789.8 |
| Cancel by ID | 128.9 | 147.3 | 144.5 | 144.1 | 142.4 | 139.4 |
| Post | 125.2 | 139.7 | 134.5 | 133.6 | 132.8 | 130.7 |
| Alternating cancel and post | 136.6 | 138.5 | 146.3 | 146.7 | 146.6 | 144.3 |
| Sweep eight prices | 418.4 | 461.8 | — | 481.3 | — | 448.8 |

After turnover, the default shared pool improved throughput over the 1M-slot
shared pool by **38.6%** on each side. It won all seven rounds for both asks
and bids. Exclusive blocks gained 41.2% over the 1M-slot shared pool on asks.
With both pools at 8M slots, the exclusive policy led by 1.6%. Percentages
use the median of the seven paired throughput changes.

A shared pool with one block per possible live order can always open a block
before it needs to borrow a lane. It still maintains the shared bitmap. With
just 1M slots, a cancel immediately followed by a post can reuse the sole
vacant slot directly.

| Workload | Pool | Million commands/s | P99 ns | P99.9 ns | Cache misses/command |
|---|---|---:|---:|---:|---:|
| Same price after turnover | Flat | 0.835 | 1,931 | 13,220 | 62.35 |
| | Shared 1M | 0.897 | 1,886 | 13,075 | 59.20 |
| | Shared 2M | 1.235 | 1,510 | 12,482 | 42.29 |
| | Shared 2.5M | 1.246 | 1,527 | 12,595 | 42.20 |
| | Shared 8M | 1.249 | 1,527 | 12,634 | 42.19 |
| | Exclusive | 1.266 | 1,505 | 12,604 | 42.15 |
| Cancel by ID | Flat | 7.760 | 794 | 2,286 | 11.47 |
| | Shared 1M | 6.788 | 794 | 2,474 | 10.83 |
| | Shared 2M | 6.920 | 795 | 2,598 | 10.49 |
| | Shared 2.5M | 6.942 | 793 | 2,447 | 10.51 |
| | Shared 8M | 7.022 | 793 | 2,254 | 10.46 |
| | Exclusive | 7.176 | 791 | 2,279 | 10.67 |

P99.9 for same-price fills changed less than throughput. Per-command timings
include clock overhead and system interference.
See the [million-order tail study](million-order-tail.md) for context on this host.

A separate Clang 21.1.8 run compared the ask-side FIFO tests and 90% hot
cancel and churn cases. After turnover, exclusive blocks gained 59.5% over
the 1M-slot shared pool and 5.2% over the 8M-slot shared pool. Alternating
cancel and post still favored the 1M-slot shared pool. The size of a small
difference at equal slot counts depends on the compiler.

## What changes after turnover

The FIFO generator interleaves eight rounds of arrivals across 125,000 prices,
shuffling prices independently in each round. Initially every blocked policy
keeps all 875,000 neighboring FIFO pairs in the same block. For `fifo-churn`,
each randomly chosen original order is cancelled and immediately replaced
with a new ID. Replacement prices follow the original arrival sequence. This
restores exactly eight makers at each price. The setup runs outside the timer.

An offline walk followed every FIFO link immediately after replacement, before
warm-up. A mixed block contains orders from more than one price. Idle lanes
below count holes in occupied blocks. Fully unused blocks are the difference
between reserved and occupied blocks.

| Pool | Book MiB | Blocks reserved | Occupied | Mixed | Idle lanes | FIFO pairs in one block |
|---|---:|---:|---:|---:|---:|---:|
| Flat | 87.48 | — | — | — | — | — |
| Shared 1M | 87.61 | 125,000 | 125,000 | 125,000 | 0 | 5 |
| Shared 2M | 118.27 | 250,000 | 161,939 | 0 | 295,512 | 838,061 |
| Shared 2.5M | 133.59 | 312,500 | 161,939 | 0 | 295,512 | 838,061 |
| Shared 8M | 302.18 | 1,000,000 | 161,939 | 0 | 295,512 | 838,061 |
| Exclusive | 302.06 | 1,000,000 | 161,939 | 0 | 295,512 | 838,061 |

The four larger pools used a peak of 231,246 blocks during replacement.
A steady live count can hide a higher transient block count. With the same
1M-order capacity and only 800,000 live orders, the 1M-slot shared pool still
mixed 63,858 blocks. For that workload the same-price takers after turnover
took 995.1 ns with 1M slots, 770.8 ns with the automatic budget and
751.2 ns with exclusive blocks. The [allocation bounds](semantics.md#order-blocks)
explain the larger reservation required to guarantee exclusive ownership under
every price distribution.

## Sizing for a longer run

A separate replay started with one million orders on both sides combined,
with a 90% hot price probability. It used the same churn generator for 4,194,304
cancel and replacement pairs. It then alternated buys and sells of eight units
without replenishment. After 8,192 warm-up takers, 61,348 of 65,536 measured
takers filled at a single price. Each result below is the median of seven runs.

| Slot budget | Book MiB | Peak blocks | Mixed blocks before fills | ns/taker |
|---|---:|---:|---:|---:|
| Shared 1M | 87.61 | 125,000 | 125,000 | 828.2 |
| Shared 2M | 118.27 | 250,000 | 20,586 | 568.9 |
| Shared 2.5M | 133.59 | 288,730 | 0 | 525.1 |
| Shared 3M | 148.92 | 288,730 | 0 | 529.7 |
| Exclusive 8M | 302.06 | 288,730 | 0 | 505.4 |

For this stream, 2.5M shared slots preserved the same placement as exclusive
blocks and reduced total reservation by 55.8%. Size the pool against peak
block demand during turnover. The final number of live levels alone misses
fragmentation from earlier cancellations.

## Reproduction

The primary matrix covered 17 workloads in 546 runs. It used GCC 15.2, C++26,
`-O3 -DNDEBUG -g -march=x86-64` on an Intel Core i7-11700T, Linux logical
CPU 5, SMT enabled, powersave governor. Prices
and quantities were 64 bits. All cases used linear IDs and no prefetch.
Each round shuffled cases and policies, checked the result, trade and final
FIFO digest, and replayed each input separately for throughput and latency.

```sh
mkdir -p build/order-blocks
python3 benchmarks/simd_matrix.py --suite=blocks --out=build/order-blocks \
    --cpu=5 --arch=x86-64 --jobs=3 --repeat=7 --perf > build/order-blocks/summary.csv
```

Select an available CPU. Omit `--perf` if grouped userspace counters are
unavailable. The runner keeps individual observations in `raw.csv`. Use
`--reuse` to repeat with the same binaries. To change compiler, pass
`--cxx=clang++-21` with a fresh output directory. The `flat` profile is the
baseline for the CSV rate columns. The `shared_blocks` profile uses the
automatic slot budget.
The `shared_1x`, `shared_2x` and `shared_8x` profiles run the same binary with
`--order-slots` set to 1,000,000, 2,000,000 and 8,000,000. The `order_slots`
column records the effective budget. The live order limit, price pool and ID
table stay fixed. `order_pool_bytes` includes order metadata and alignment padding.
`total_bytes` counts book reservations excluding the book object, allocator
overhead and input trace.

The [workloads](performance.md#order-book-inputs-and-timing) use 8,192 warm-up
commands. Each fill test times 65,536 takers. Replenishment goes behind
all remaining makers between batches. The takers in these FIFO tests only
reach the original or replaced levels. Each cancellation, posting or churn
test times 524,288 commands, with a 90% hot price probability in the tables.
Each cancel and post counts separately. Hardware events cover throughput
batches only. Divide `cache_misses` by `ops` for misses per command.
