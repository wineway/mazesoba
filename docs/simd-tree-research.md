# SIMD search and updates in mutable price trees

**Recommendation as of 2026-12-19.** Keep the two existing trees and make
unsigned 64-bit node search the first opt-in experiment. Test masked shifts
separately for books with frequent level creation and removal. Keep the
current small-book path, dense interval and 128-bit layout. The largest
risk of a global switch is slower processing of small books and some sweeps.

In 100,000-order sparse churn, AVX-512 search and masked shifts together
raised throughput by 25% to 29% for B+ and 39% to 43% for B-tree across
two compilers. The same change slowed B-tree ask sweeps by 7% to 9%.
See the [paired trials](#isolate-search-from-shifts) and
[AVX2 results](#avx2-search-on-the-same-machine).

This review extends the [SIMD plan](simd-optimization-plan.md). All local
measurements use the headers or experimental copies from
[cc8a645](https://github.com/wineway/mazesoba/tree/cc8a645c1dd755438fbe6dcae5e2db509f1b162c).
The library, defaults and snapshot format are unchanged. The numbers measure
complete commands in mazesoba. Third-party implementations served as
design references and were excluded from the timings.

## Which commands use the tree?

The [book](../include/mazesoba/order_book.hpp) can append to its cached
best level directly. Other resting orders use `get_or_insert`. A cancellation
needs price erasure only when the queue becomes empty. Removing the best
level uses `pop_best`, which already knows the position. The
[hybrid index](../include/mazesoba/detail/price_index.hpp) handles in-range
prices with one slot array and two bitmaps.

An independent instrumented run counted node-level lower bounds and the
number of leaf entries shifted by `node::insert` and `node::erase`. A shift
of one entry moves a price and its level slot. The counts exclude bulk
copies in splits and merges. Each column is per timed command.

| Workload | B+ searches | B+ entries shifted | B-tree searches | B-tree entries shifted |
|---|---:|---:|---:|---:|
| Sparse churn | 3.906 | 13.72 | 3.871 | 10.03 |
| 90% hot, tree only | 1.648 | 1.43 | 1.624 | 1.05 |
| Same stream, hybrid | 0.299 | 1.42 | 0.296 | 1.06 |
| 100% dense | 0 | 0 | 0 | 0 |
| Buy through eight asks | 0 | 227.82 | 0 | 171.59 |
| Sell through eight bids | 0 | 0.56 | 0 | 0 |

Both trees store ascending keys. Erasing the minimum moves the suffix,
whereas erasing the maximum usually moves no leaf entries. This asymmetry
explains why search-only benchmarks miss an important update cost. See
the [structural counts](simd-tree-profiles.csv) for both directions.

## Research and implementations

### Dynamic trees

- [Tsitsigkos et al., BS-tree, ICDE 2026](https://dtsitsigkos.github.io/assets/files/papers/2026_ICDE.pdf)
  use unsigned SIMD rank, gaps filled from the next live key, occupancy
  bits and optional frame-of-reference compression. The
  [single-threaded implementation](https://github.com/dTsitsigkos/BsTree-A-gapped-data-parallel-B-tree/blob/70cce99afb634087c8742e76a3145c915c2d26a9/src/single_thread/bstree.h#L129-L165)
  searches 16 full-width keys with two AVX-512 comparisons. The paper's
  leaf benchmark omits payloads. Its inner separators need upper bound.
  Our B+ separators need lower bound. See the capacity constraint below.
- [Slotin's B-minus tree](https://en.algorithmica.org/hpc/data-structures/b-tree/)
  uses child maxima, a compact mask for rank and masked stores for
  insertion. It illustrates 32-bit keys and sketches deletion. Here the
  key and slot arrays must move together at different lane widths.
- [Brie-tree](https://github.com/Amanieu/brie-tree/blob/9f79eaea94f3c089ba272125a38013c30bc06239/src/node.rs#L1-L46)
  separates length from key padding. Its
  [search](https://github.com/Amanieu/brie-tree/blob/9f79eaea94f3c089ba272125a38013c30bc06239/src/simd/mod.rs#L130-L184)
  narrows large power-of-two arrays before the vector step.
  [AVX-512](https://github.com/Amanieu/brie-tree/blob/9f79eaea94f3c089ba272125a38013c30bc06239/src/simd/avx512.rs#L52-L67)
  counts smaller `u64` keys. `u128` uses the generic search. Its
  [AVX2](https://github.com/Amanieu/brie-tree/blob/9f79eaea94f3c089ba272125a38013c30bc06239/src/simd/avx2.rs#L67-L118)
  and [NEON](https://github.com/Amanieu/brie-tree/blob/9f79eaea94f3c089ba272125a38013c30bc06239/src/simd/neon.rs#L62-L81)
  implementations are useful references for packing comparisons.
- [bbtree's vector count](https://github.com/XiangpengHao/bbtree/blob/6b74e0420bf92c418a46a8c4127f9c59ae94a90c/bbtree/src/tree/node/vector_count.rs#L1-L28)
  handles irregular capacities explicitly, including 28 to 31 eight-byte
  slots. It clips comparison masks to the live length. This fits the
  31-key B-tree without adding a dummy key or a persistent occupancy mask.
- Two C++ implementations illustrate alternatives.
  [fast-containers](https://github.com/kressler/fast-containers/blob/f804a0db8d5e62085261bb5a2082f1bf44e1a491/include/fast_containers/dense_map_simd.ipp#L505-L580)
  flips the sign bit for unsigned AVX2 comparisons and exits by block.
  [frozenca's BTree](https://github.com/frozenca/BTree/blob/924230033c9696758958e7ea6877c21da24ea2da/include/fc/btree.h#L149-L161)
  restricts its SIMD path to selected set configurations. Its
  [signed comparisons](https://github.com/frozenca/BTree/blob/924230033c9696758958e7ea6877c21da24ea2da/include/fc/comp.h#L27-L44)
  need adaptation for unsigned prices.

### Other search designs

- [Zeuch et al., EDBT 2014](https://openproceedings.org/EDBT/2014/paper_107.pdf)
  arrange k-ary pivots for contiguous loads. [DB+ tree, 2023](https://doi.org/10.1016/j.is.2023.102287)
  stores distinguishing bits for branching. [B-Trees Are Back, SIGMOD 2025](https://www.cs.cit.tum.de/fileadmin/w00cfj/dis/papers/btrees-are-back.pdf)
  studies hints, SIMD fingerprint filters and selectively dense leaves
  on pageable nodes, typically 4 KiB. Our contiguous key arrays already
  allow full comparisons. Extra pivots or fingerprints cost maintenance
  on each write and a fingerprint alone gives no insertion position.
  Evaluate a dense interval first for instruments with a stable hot band.
- [SEA 2025's SIMD-BTree and sampled variant](https://doi.org/10.4230/LIPIcs.SEA.2025.5)
  and [Groot Koerkamp's S+ trees](https://curiouscoding.nl/posts/static-search-tree/)
  target static inputs. Implicit child offsets and pipelined independent
  lookups suit a separate immutable analytics index. A live split, merge
  or sample rebuild would change their cost model.
- [PALM](https://www.vldb.org/pvldb/vol4/p795-sewall.pdf) preserves serial
  results for batches of index operations. [Harmonia](https://cs.tulane.edu/~lpeng3/papers/tpds-20-1.pdf)
  separates query and update phases. [PlanB, 2026 preprint](https://arxiv.org/abs/2604.14650)
  uses a linearized B+ tree for batched IPv6 longest-prefix queries.
  One taker here can delete several levels and rest a residual. The next
  command must observe all of that work. Keep matching in log order.
  Overlap independent books or prepare pure ID hashes for ready commands.

### Two traps in a direct BS-tree port

1. **Equality changes routing.** The paper reserves the maximum key as
   infinity and uses the next child's minimum as a separator. For child
   maxima `[100, 105]`, a query for `100` in our
   [B+ tree](../include/mazesoba/detail/bplus_tree.hpp) must select child
   zero. Counting `<= 100` selects the wrong child. In our
   [B-tree](../include/mazesoba/detail/btree.hpp) equality can resolve to
   an internal level. Both trees can share the rank of keys strictly below
   the query. Keep `2^64 - 1` and `2^128 - 1` representable.
2. **Occupancy is a capacity guarantee.** Section IV of the
   [paper](https://dtsitsigkos.github.io/assets/files/papers/2026_ICDE.pdf#page=5)
   tolerates underfull nodes. The released code has
   [arena growth paths](https://github.com/dTsitsigkos/BsTree-A-gapped-data-parallel-B-tree/blob/70cce99afb634087c8742e76a3145c915c2d26a9/src/single_thread/bstree.h#L48-L125).
   Repeatedly leaving one live key in old leaves while splitting new
   leaves invalidates the [current pool bound](semantics.md#price-index-pool)
   if rebalancing is dropped. A gapped prototype must still repair
   underflow, find both live endpoints, skip replicas during visits and
   keep every real key paired with exactly one slot. Compression also
   needs a worst-case expansion path inside the startup reservation.

## Local search experiments

All timings below are medians in ns per command. The first two trials
use GCC and 100,000 active orders alternating cancels and posts on a
tree-only index. Each variant sees the same command stream. The
[results](simd-tree-results.csv) include the trial series, output digests,
latency percentiles, counters and reserved bytes.

The production 64-bit price index uses 512-byte nodes with 40 B+ keys or
31 B-tree keys. With AVX-512F, compare eight prices at a time. Use
unaligned loads at offsets `0, 8, 16, 24, 32` or `0, 8, 16, 23` in keys.
The final two B-tree blocks share key 23. OR the masks at the actual
offsets so this key contributes just one bit.

| Search trial, nine rounds | B+ | B-tree |
|---|---:|---:|
| `stock` runs the current loop | 132.96 | 132.31 |
| `stop` finds the first set bit with a stop at `used` | 111.52 | 106.65 |
| `rank` counts smaller live keys with `popcount` | 112.46 | 105.28 |
| `block` exits at the first block that resolves the query | 125.95 | 122.61 |
| `short` reads one block for `used <= 8`, all blocks otherwise | 107.55 | 108.58 |

The stop-bit version reduced branch misses per command from 8.10 to
2.62 for B+ and from 8.34 to 3.00 for B-tree. The rank and stop-bit
variants were close. Block exits brought the miss counts back to 4.86
and 5.01 respectively.

The nine-round `more` suite tested two more ideas on the same sparse churn.
Narrowing to a 16-key window via scalar pivots (`shrink`) took 121.71 / 112.50 ns
(B+ / B-tree). The paired stop-bit controls took 112.51 / 106.16 ns.
Maintaining maximum-valued padding (`pad`) took 115.02 / 109.72 ns. A real maximum
remained legal because the rank used strict less-than and the node
retained its length. Padding added work on allocation, split, erase and
borrowing. In B-tree repair, the old last key of a donor must be copied
to the parent before that cell can be overwritten.

## Isolate search from shifts

The `factor` suite crosses two changes in seven paired rounds. `stop`
changes only the 64-bit lower bound. `moves` changes only the key and slot
shifts. `shift` combines both. All keep child movement, allocation,
splits, balancing and command order intact. The baseline is the unmodified
source compiled with the same flags. Its compiler may vectorize parts.

| 100k sparse | Current | Search | Moves | Both | Both vs current | P99 / P99.9, current to both |
|---|---:|---:|---:|---:|---:|---|
| GCC B+ | 136.45 | 110.55 | 138.21 | 106.05 | +28.7% | 253 / 728 to 217 / 697 |
| GCC B-tree | 135.01 | 109.08 | 133.69 | 94.11 | +43.5% | 250 / 727 to 214 / 684 |
| Clang B+ | 129.64 | 113.61 | 120.40 | 103.81 | +24.9% | 250 / 727 to 214 / 680 |
| Clang B-tree | 127.06 | 105.60 | 122.58 | 91.53 | +38.8% | 253 / 726 to 223 / 689 |

Both changes together won all seven rounds against current in every
row. On GCC B-tree, moves alone retired 592 instructions per command
versus 547 for current, 484 for search and 447 for both. Adding the
isolated percentage changes would misstate the combined result.

| Combined throughput change | GCC B+ | GCC B-tree | Clang B+ | Clang B-tree |
|---|---:|---:|---:|---:|
| Uniform full-width prices, 100k | +38.1% | +42.7% | +26.8% | +36.8% |
| Sparse churn, 1M | +10.7% | +16.0% | +10.5% | +16.4% |
| 90% hot, hybrid, 100k | +7.4% | +10.7% | +6.5% | +7.3% |
| Buy through eight asks | +7.7% | -8.8% | +11.9% | -7.2% |
| Sell through eight bids | +2.0% | +5.1% | +0.1% | -0.8% |
| ALLT | -13.2% | -7.2% | -13.2% | -11.9% |
| UDOW | -6.1% | -11.4% | -4.9% | -15.9% |

On the same 90% hot stream, GCC B+ took 71.78 ns with the current
tree-only policy, 56.31 ns with SIMD search and 48.65 ns with the
current hybrid policy. Choose a dense band first when the distribution
supports it. The 100% dense control issued zero tree searches and shifts.
Small timing differences there are evidence of measurement and code
generation variability.

The tiny [public traces](index-performance.md#public-order-lifetimes)
peaked at 17 and 7 orders. ALLT issued 1,490 B+ node searches in 11,733
commands. Just one visited a node above eight keys. UDOW averaged 1.75
live keys per search. Both traces contain no fills. Sweep tails also
deserve separate review. On Clang B+, buying eight asks improved throughput
while median P99.9 rose from 609 to 1,713 ns. Treat that tail as a warning
given the short sweep runs and OS noise.

## Capacity and memory

A separate GCC suite measured the smaller capacities suggested by SIMD
implementations. The 16-key B+ experiment limits a 256-byte node to two
vectors of prices. The 20-key version uses its natural capacity. The
B-tree needs odd capacity for promotion. Times are for 100k sparse churn
over nine rounds. Compare only within this table.

| Tree | Node bytes | Keys | Reserved tree bytes | Current search and moves | SIMD search | Both |
|---|---:|---:|---:|---:|---:|---:|
| B+ | 512 | 40 | 2,698,752 | 148.04 | 121.28 | 110.47 |
| B+ | 256 | 20 | 2,846,464 | 152.21 | 116.19 | 104.17 |
| B+ | 256 | 16 | 3,659,008 | 148.35 | 117.17 | 99.61 |
| B-tree | 512 | 31 | 3,415,040 | 141.84 | 114.18 | 98.56 |
| B-tree | 256 | 15 | 3,657,984 | 149.36 | 115.99 | 105.17 |

With both optimizations, shrinking B+ to 16 keys gained 10.9% over 40
keys at a 35.6% larger pool. With the hybrid stream the same comparison
was 47.33 vs 47.68 ns. Lower minimum occupancy forces a larger reservation
even when nodes are individually smaller. Keep the current geometries
as controls. The 20-key B+ is an additional candidate if a 5.5% larger
tree pool fits the deployment budget.

A `guard-shift` experiment used the original search and moves for leaves
of up to eight keys and retained ordinary moves on the two B-tree endpoint
deletion paths. B-tree ask sweep time fell from 382.38 to 363.76 ns,
still above the 354.00 ns control. The guard also lost to current on
both small public traces. Prefer selecting the original implementation
for small books at book construction over assuming a universal cutoff.

## Compression and 128-bit prices

The [generator](../benchmarks/workload.hpp) places cold prices in a
band of 1,048,576 possible values per side. Sparse routing says little
about the range of keys inside a node. In 64-bit sparse churn, every
one of 255,961 B+ leaf searches had a live span fitting 16 bits.
With uniform full-width prices, only 2 of 362,140 nonempty B+ leaf
searches did. These are access-weighted observations. They do not
establish that storing compressed keys would speed up updates.

The [compact BS-tree implementation](https://github.com/dTsitsigkos/BsTree-A-gapped-data-parallel-B-tree/blob/70cce99afb634087c8742e76a3145c915c2d26a9/src/single_thread/compact_bstree.h#L170-L232)
motivated a narrower experiment. Keep two 64-bit arrays in the existing
768-byte node and compute differences only during search. The `split`
control searches low words when every high word is the same. Otherwise
it searches high words and resolves ties with full comparisons.
`delta` adds a path for different high words when the last live key
minus the first fits in 64 bits. Compare the query with both endpoints
at full width before narrowing. Inside that interval, subtracting the
first low word modulo `2^64` gives the exact unsigned distance.

| Distribution | B+ current | B+ split | B+ delta | B-tree current | B-tree split | B-tree delta |
|---|---:|---:|---:|---:|---:|---:|
| Generated sparse | 147.21 | 140.55 | 136.68 | 150.94 | 134.40 | 137.81 |
| Full-width uniform | 137.98 | 132.17 | 130.46 | 143.11 | 130.97 | 131.56 |
| 2,048 high words | 137.03 | 151.40 | 144.00 | 145.88 | 145.14 | 138.45 |
| One band crossing `2^127` | 135.00 | 134.04 | 126.83 | 142.42 | 130.08 | 124.96 |
| 2,048 disjoint bands | 140.78 | 153.09 | 150.80 | 142.78 | 151.08 | 150.72 |

On the 2,048-high-word trace, 40.9% of nonempty B+ leaf searches had
one common high word and 85.5% had a span fitting 64 bits. The extra
coverage helped relative to `split`, yet `delta` still lost all nine
rounds against current B+. Both trees lost all nine on disjoint bands.
Keep exact full-width storage as the default. Quantity precision and
width are independent of the price search.

## AVX2 search on the same machine

The `v3` suite uses GCC and `-march=x86-64-v3` throughout. Flip the high
bit of both operands for [signed 64-bit comparisons](https://clang.llvm.org/doxygen/avx2intrin_8h.html).
The `early` path exits on a resolved four-key block and finishes with a
scalar tail. The `four` path joins four-bit masks in key order and counts
trailing ones, capped at the live count.

The `pack` path blends pairs of compare results into eight 32-bit lanes
before extracting a single mask. The resulting bit order is interleaved.
Rank only needs a count, so a compile-time table maps each live length to
the corresponding valid bits, excluding overlap in the last block. Its
entries occupy 328 bytes for B+ and 256 bytes for B-tree, shared across
books of the same shape. All three variants use ordinary moves.

| Sparse churn, nine rounds | Current | Early | Four-bit masks | Packed rank | Packed rate change |
|---|---:|---:|---:|---:|---:|
| B+ | 141.72 | 135.87 | 134.47 | 122.56 | +15.6% |
| B-tree | 138.87 | 135.57 | 127.25 | 120.00 | +15.7% |

Packed rank won eight of nine sparse trials for each tree. It gained
3.5% / 4.5% on mixed prices and lost 17.6% / 4.9% on UDOW. The B+
packed P99 in sparse churn was 257 ns, higher than 238 ns with four-bit
masks. Test both on the intended CPU. Cross-suite differences also
include compiler target changes.

## Conditions for implementation

1. For masks in key order, use `popcount(lt & ((1ULL << used) - 1))`
   or `countr_zero(ge | (1ULL << used))`. Bit `i` of `lt` means
   `key[i] < query`, and bit `i` of `ge` means `key[i] >= query`.
   Sorted live keys imply that both definitions select the
   first qualifying price. For `used == 0` they return zero. An out-of-range
   shift is invalid, so handle larger custom nodes separately.
2. The [pool](../include/mazesoba/detail/pool.hpp) value-initializes these
   arrays. Stale suffixes need no ordering. Never read indeterminate
   values or outside an array. If initialization changes, use masked
   loads or a bounded tail. Avoid alignment assumptions on keys inside
   a cache-line-aligned node.
3. For a one-entry shift, use `(1ULL << end) - (1ULL << pos)` to select
   `[pos, end)`. Insert with `end = old_used`, loading from the high
   end first and storing one position right. Erase with `end = new_used`,
   loading from one position right, low end first. Slice the same mask
   for eight prices or sixteen slots per [AVX-512F vector](https://clang.llvm.org/doxygen/avx512fintrin_8h.html).
   Never write an inactive lane. The proof obligation is equality of
   the resulting live sequence of pairs to scalar insert or erase, with
   every unaffected pair unchanged.
4. Select a supported policy once per build or book. Keep scalar
   available and avoid target flags on other consumers. Preserve
   single-owner FIFO callbacks, preallocation, command order and
   [logical recovery](semantics.md#snapshots-and-recovery). Rerun
   differential and snapshot tests across policies before shipping.
   Avoid storing any ISA, rank, padding or pointer in a snapshot.
5. Require paired trials on the deployment CPU and representative
   order logs before enabling any option. Include a zero-search control,
   both sweep directions, tiny books, full-width prices and P99.9.
   Measure NEON on ARM hardware independently.

## Measurement and checks

The Linux x86-64 host was an Intel Core i7-11700T with SMT enabled,
pinned to logical CPU 5. The [benchmark](../benchmarks/order_book.cpp)
used GCC 15.2 or Clang 21.1.8, C++26 and `-O3 -DNDEBUG -g -march=native`
except for the `v3` target above. All runs used 64-bit quantities,
linear IDs and zero prefetch distance. No exchange data was committed.

- The six suites ran 5,129 trials. Variants and workloads were shuffled
  within each round. Each process used a batch throughput pass and
  a separate timed-per-command pass with clock overhead. The
  [measurement protocol](index-performance.md#measurement-protocol)
  describes warmup and counters. No latency here includes networking,
  persistence or scheduling. Core frequency and OS activity varied.
  Compare changes against the control in each group.
- `sparse` is tree-only churn with 100,000 live orders, `--hit=0` and
  262,144 timed commands. `small` uses 4,096 orders. `million` uses
  1,000,000 orders and 524,288 commands. `hot` and `mixed` use `--hit=90`
  with widths 0 and 8,192. `dense` uses `--hit=100 --width=8192`.
  Each sweep uses 32,768 timed takers. Its setup is outside the timer.
- The full-width and clustered traces time population of 100,000 orders
  and 131,072 random cancel and new-order pairs. Uniform prices
  span the positive key domain. `ties` uses 2,048 consecutive upper
  words around `2^63` and random low words. `crossing` spans a band of
  width `2^63` centered on `2^127`. `clusters` uses bands of that width
  spaced `2^65` apart. The [public sample instructions](index-performance.md#reproduce-the-public-traces)
  describe ALLT and UDOW.
- [Trial summaries](simd-tree-results.csv) cover the sparse rows of
  `search` and `more` plus all `factor`, `geometry`, `wide` and `v3`
  rows. `rate_pct` is 100 times the ratio of current to candidate
  median time minus 100. `paired_rate_pct` uses the median of within-round
  changes. `wins` counts faster rounds against `stock` in that suite,
  compiler, tree and workload. `small-` and `sixteen-` label 256-byte
  nodes. The unprefixed `stock` always uses the project's node budget.
  The [structural run](simd-tree-profiles.csv) counts only commands
  in measured batches of a separate instrumented executable.
- All variants agreed on operation, fill and live counts and the digest
  of results, trades and final FIFO visits. Pool reservations agreed
  at fixed geometry. The 64-bit search and shift experiments included
  lower-bound comparisons against `std::lower_bound`, protected pages
  on both array boundaries, tree tests, allocation checks and differential
  replay. The 128-bit experiment included spans of `2^64 - 1` and `2^64`.
  The checks complement the [proof goals](semantics.md#proof-goals-for-lean).
- GCC ASan and UBSan passed on the combined search and shift tree,
  matching, differential, exhaustive, allocation and boundary tests.
  Leak detection was disabled. An earlier standalone move test with
  inline stack arrays faulted with ASan's stack-use-after-return mode.
  Disassembly showed an aligned load on a misaligned instrumented stack
  address. Passing arrays through a separate non-inlined test function
  and testing actual page boundaries both passed with that mode enabled.
  Retest compiler and sanitizer combinations before deployment.
