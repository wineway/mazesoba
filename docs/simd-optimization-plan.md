# SIMD optimization plan

**All five phases are implemented and tested.** The original defaults remain
in place. See the [API examples](../README.md#optional-price-and-maker-optimizations)
and [measurements of the integrated implementation](simd-performance.md) for
deployment guidance. The design and earlier prototype results follow below.

| Phase | Implementation | Verification |
|---|---|---|
| P0-1 | [Shared node search](../include/mazesoba/detail/node_search.hpp) and [paired shifts](../include/mazesoba/detail/node_shift.hpp) | [All occupancies and move ranges](../tests/node_search.cpp), [tree mutations](../tests/tree.cpp) |
| P0-2 | [Grouped maker locations](../include/mazesoba/detail/grouped_id_index.hpp) | [Collisions and encoding](../tests/indices.cpp), [residuals and restore](../tests/order_book.cpp) |
| P1-1 | [Hash preparation](../include/mazesoba/detail/ready.hpp) and [ordered execution](../include/mazesoba/order_book.hpp) | [Callback stream and short batches](../tests/ready.cpp) |
| P1-2 | [Split high and low words](../include/mazesoba/detail/node_keys.hpp) | [Exact rank and layout](../tests/node_search.cpp), [recovery](../tests/differential.cpp) |
| P2 | [Paired replay](../benchmarks/simd_matrix.py) and [node benchmark](../benchmarks/node_search.cpp) | [Policy matrix](../tests/policies.hpp), [finite domain](../tests/exhaustive.cpp), [large replay](../tests/simd_replay.cpp), [allocation checks](../tests/allocation.cpp) |

The [tree research review](simd-tree-research.md) adds experiments on
AVX2 packing, masked shifts, node capacity and 128-bit differences. Keep
search and movement independently selectable in experiments. The combined
path improves sparse churn and regresses on some sweeps and small books.

The measurements below come from isolated prototypes based on
[7158bae](https://github.com/wineway/mazesoba/tree/7158bae67fcc62963aef7819df7acc5b13f81371).
They compare complete commands on an Intel Core i7-11700T using GCC 15.2
with `-O3 -DNDEBUG -g -march=native`. Each comparison uses seven paired
rounds except the 64-bit price table, which pools two sets of seven.

| Phase | Deliverable | Decision to make |
|---|---|---|
| P0-1 | Shared lower bound for 64-bit price keys | Which CPUs and node occupancies benefit from SIMD? |
| P0-2 | Faster removal of fully filled makers with grouped IDs | Does a location hint pay for its placement cost and tail latency? |
| P1-1 | Prepare ID hashes for commands already available | Does vectorization improve on scalar hash reuse with the same prefetch schedule? |
| P1-2 | Experimental layout for 128-bit price keys | Which high-word distributions justify maintaining two arrays? |
| P2 | Replay, validate and select policies | Which combinations merit deployment on the target CPU and instrument? |

## Contracts across phases

- Preserve the [matching semantics](semantics.md), public types, template
  defaults, independent price and quantity widths, and integer precision.
  Keep the single-owner FIFO loop, maker-price callbacks, capacity checks
  and rejection behavior sequential.
- Preserve startup preallocation, zero steady-state allocation and the
  current order and tree node byte budgets. Leave cached best-price removal
  and single-word bitmap operations unchanged.
- Treat SIMD masks, hash buffers and location hints as derived data.
  Keep logical snapshots portable across policies. Restore must preserve
  validation order and rollback. The application owns the committed log
  position and schedules work between commands.
- Keep the scalar path as a correctness oracle and fallback. Select a
  supported implementation at build time or once at startup. Avoid CPU
  feature checks per node and target-specific flags on all consumers.

## P0-1. Search 64-bit sparse price nodes

1. Extract the current scalar search from the [B+ tree](../include/mazesoba/detail/bplus_tree.hpp)
   and [B-tree](../include/mazesoba/detail/btree.hpp) into a shared internal
   helper. Test it against `std::lower_bound` before adding vector paths.
2. Compare a compiler-vectorizable count of smaller live keys with AVX2,
   AVX-512F and AArch64 NEON implementations. Preserve unsigned ordering.
   For signed AVX2 comparisons, flip the sign bit on both operands.
3. For a mask implementation, select the first key at least as large as
   the query. Add a stop bit at `used` when it fits the mask. Keep all
   price values valid, including the maximum. Handle other node capacities
   with a bounded tail or scalar fallback.
4. The [price index](../include/mazesoba/detail/price_index.hpp) uses
   512-byte nodes with 40 B+ keys or 31 B-tree keys. The key arrays can
   be unaligned. Never load beyond the array or read uninitialized lanes.
   Test every occupancy, stale suffixes, exact hits, misses, the sign-bit
   boundary, splits, merges and root contraction.

The [Lean node model](lean-storage-verification.md) proves the
[rank contract](semantics.md#sparse-node-refinement). The result lies in
`[0, used]`, all live keys before it are smaller, and all live keys from it
onward are greater than or equal to the query.

The AVX-512 prototype used the existing layout and linear ID index. Each
round alternated cancels and posts for 262,144 timed commands at 100,000
live orders. Times are medians in ns per command. The mixed workload
places 90% of prices in the 8,192-wide dense interval.

| Price index | Current | Prototype | Throughput change |
|---|---:|---:|---:|
| B+ tree, sparse | 134.30 | 112.23 | +19.7% |
| B-tree, sparse | 133.03 | 106.37 | +25.1% |
| B+ tree, mixed | 48.77 | 46.97 | +3.8% |
| B-tree, mixed | 48.60 | 46.86 | +3.7% |

On the [small public traces](index-performance.md#public-order-lifetimes),
full-node scans reduced throughput by 10.9% for ALLT and 14.8% for UDOW.
Measure a scalar cutoff on small nodes. Keep scalar search available for
small books. Native ARM measurements are still pending.

Follow up with the [paired search and shift trials](simd-tree-research.md#isolate-search-from-shifts).
First compare stop-bit search with clipped rank and packed AVX2 masks.
Then evaluate moving each price with its level slot under a shared mask.
Keep an independent control for endpoint deletion. Require the same live
sequence before reusing the implementation in either tree.

## P0-2. Remove a known maker

[Matching](../include/mazesoba/order_book.hpp) already knows the maker's
order slot. Compare the current second ID lookup with a search for that
slot and two location hints. The [grouped index](../include/mazesoba/detail/grouped_id_index.hpp)
keeps surviving entries in place. Retain its SSE2 and NEON tag filters,
full ID checks for external lookups and exact overflow counts.

- First store the lane in one byte for entries in their home group.
  Use a reserved value to signal a full probe for displaced entries.
- Separately test a three-byte bucket where the group count is at most
  `2^20` (capacity up to 6,291,456 orders). Fall back above that limit.
  Check the encoding boundary and order node size at both quantity widths.
- Set hints on every placement, including residuals, slot reuse and
  restore. Verify wraparound, displaced entries, collisions and holes.
  Exclude linear probing from location caching because deletion moves entries.

With placements included, the one-byte and three-byte prototypes improved
multilevel replay throughput by 10.7% and 14.8%. The one-byte version raised
deep FIFO P99.9 from 445 to 501 ns. The three-byte version raised mixed
cancel/post P99.9 from 401 to 495 ns. Include those workloads in the
decision alongside isolated sweeps.

## P1-1. Prepare hashes for ready commands

Start with scalar reuse of [the ID hash](../include/mazesoba/detail/id_index.hpp).
Compare scalar and SIMD preparation of eight hashes in a fixed buffer.
Measure issuing all hints together and one hint per command. Include
preparation in the timed path. Process short tails immediately and never
wait to fill a batch.

Keep hashes private and bound to their original commands. Resolve every
ID against current state at application time. Never carry a lookup result
or vacancy across commands. Test cancellation, ID reuse, partial fills and
all tail lengths. Compare each result and callback with sequential replay.
Keep coroutine scheduling and persistence outside the kernel.

At one million live orders with grouped IDs, block preparation improved
throughput by 3.7% over existing prefetch. Staggered hints reduced that
gain to 1.4%. Isolate the effect of the hint schedule before adopting SIMD.

## P1-2. Evaluate split 128-bit price keys

Keep the current layout as the default. Experiment with separate high and
low word arrays inside the 768-byte nodes. When every live high word is
equal, check the query's high word first, then search the lows on equality.
Otherwise locate the first qualifying high word and refine ties using exact
unsigned comparisons. Move both arrays together during every tree mutation.

On random full-width prices, the split layout with selective column search
improved throughput by 4.1% in the B+ tree and 11.6% in the B-tree. With
2,048 or 8,192 possible high words, B+ throughput fell by 7.3% and 9.0%.
Test uniform, random and clustered high words, both sweep directions and
update costs before changing storage.

## P2. Validate and select policies

- Run [differential tests](../tests/differential.cpp) against the
  [reference model](../tests/reference.hpp), exhaustive tests, allocation
  checks and sanitizers. Cover both sparse trees, hybrid on and off, both
  ID policies and all four width combinations. Verify cross-policy recovery.
- Use the [benchmark protocol](index-performance.md#measurement-protocol)
  with the same compiler flags, CPU and input per pair. Compare each phase
  alone, then combine the winners. Include small books, 100,000 and
  1,000,000 live orders, dense and sparse prices, both sides, deep queues
  and representative [command logs](index-performance.md#how-to-replay-an-order-log).
- Record generators, compiler flags and paired results for each candidate.
  Keep private logs outside the repository. Report throughput, P99, P99.9,
  branch misses, reserved bytes and output digests.
- Require identical results, trades, FIFO order and logical snapshots.
  Keep a candidate opt-in if gains depend on the workload or tail latency
  regresses. Preserve the existing defaults until representative traces
  support a change. Reverting a policy must require no log migration.
