# Batch optimization plan

**Keep `apply` for individual commands and `apply_ready` for available work.**
Start with cancellation prefetch. Evaluate planned leaf updates as an opt-in
policy for sparse books. Keep the current defaults until representative
replays show a benefit within the target instrument's latency budget.

The [ready API](../README.md#applying-ready-commands) already prepares eight
ID hashes at a time and can prefetch the next block. The measurements below
come from isolated prototypes. The remaining work is to integrate, verify
and evaluate the following changes.

| Phase | Deliverable | Decision |
|---|---|---|
| P0 | Reproducible span and latency benchmarks | How much ready work should the owner drain per turn? |
| P1 | Optional cancellation prefetch | Does earlier access to levels and FIFO neighbors improve command latency? |
| P2 | Internal batched lookup for B-trees and B+ trees | Which widths overlap independent reads effectively? |
| P3 | Ordered edits using candidate leaves | Does reusing a path justify its validation cost and tail latency? |
| P4 | Separate snapshot bulk-loading experiment | Can a sorted build shorten recovery within the existing memory budget? |

The first milestone is a paired benchmark and an opt-in cancellation
prefetch policy (P0 and P1). P3 can reuse the traversal work from P2.
P4 can proceed independently of the live matching experiments.

## Evidence behind the priorities

The comparison used [8152b00](https://github.com/wineway/mazesoba/tree/8152b00836d21669d6d5b5d5071564bf71ebda29),
one pinned thread on an i7-11700T, GCC 15.2 and
`-O3 -DNDEBUG -g -march=native`. Entries are median ns per command over seven
paired rounds in shuffled order. All ready variants received 64 commands.
The last column adds leaf planning to the same cancellation hints.

| Workload | Individual apply | Current ready | Cancel hints | Hints and leaf plans |
|---|---:|---:|---:|---:|
| 1M mixed B+ | 113.97 | 82.56 | **75.49** | 83.92 |
| 1M sparse B+ | 263.65 | 222.35 | 189.26 | **172.50** |
| 1M sparse B-tree | 289.45 | 244.86 | 200.49 | **181.82** |
| 1M tuned sparse B-tree | 250.36 | 211.69 | 181.27 | **154.44** |
| Eight-ask sweep, sparse B+ | **337.29** | 344.06 | 343.63 | 357.67 |

The first four [workloads](../benchmarks/workload.hpp) alternate shuffled
cancellations and passive posts for 262,144 timed commands at one million
live orders. In the mixed case, 90% of prices fall in an 8,192-price dense
band. The sweep times 131,072 takers at 100,000-order capacity. All runs
use 64-bit prices and quantities. The tuned case uses grouped IDs, maker bucket hints,
SIMD node search and masked shifts. Other cases use the default ID and node
policies.

Cancellation hints beat the current ready path in all seven rounds of each
million-order workload. Adding leaf planning to these hints improved sparse
B-tree throughput by 10.3% but raised command P99 from 819 to 1,203 ns. Sparse B+
gained 9.7% while P99 rose from 802 to 1,130 ns. Mixed B+ lost 10.0%
throughput. The sweep mainly consumes cached best levels. Measure these
paths separately and track the [host's variable P99.9](million-order-tail.md).

## Execution contract

- Preserve [sequential matching](semantics.md#ready-commands) at every
  command boundary. Match by price, then FIFO within a level. Emit trades
  at maker prices, then exactly one result. A rejection leaves the book
  unchanged and the next command runs.
  Never sort commands by price, combine cancellations or reserve capacity
  for a span.
- Keep the single owner, immutable input, synchronous callbacks and zero
  steady-state allocation. Use bounded scratch space independent of backlog
  length. Preserve price and quantity precisions and both integer widths.
- The coroutine or log adapter chooses contiguous ready spans, yields
  between calls and owns the committed position. Discard hints and plans
  at span boundaries. Keep them out of snapshots and persisted commands.

## P0. Measure ready spans

Extend the [book benchmark](../benchmarks/order_book.cpp) to vary caller
span length independently of the throughput timer. Compare individual
calls, manual eight-command ID lookahead, scalar hash preparation and the
existing SIMD schedule. Cover empty input, short tails, 7/8/9, 15/16/17,
32, 64, 128 and 512 commands. Include preparation in all timings.

Start with a caller cap of 32 or 64 and drain whatever is available.
Increasing the cap from 64 to 512 improved mixed 1M throughput by only
1.8% in the span experiment. At a steady million arrivals per second,
waiting for 64 commands from an empty queue adds 31.5 microseconds of mean
delay. A lone command should run immediately.

Report throughput, time through each result callback and elapsed time for
a complete 64-command group in separate passes. Measure arrival-to-result
latency when timestamps are available. Record the ready-span distribution
and the time other books wait for a scheduling turn. Never derive command
percentiles by dividing a group percentile by its size.

## P1. Prefetch cancellation data

1. In [`apply_ready`](../include/mazesoba/order_book.hpp), use the current
   [hash block](../include/mazesoba/detail/ready.hpp) to probe upcoming
   cancellations. For each live order, prefetch its price level and adjacent
   orders in its FIFO queue. Skip misses and sentinel links.
2. Discard every speculative lookup result. Resolve the ID again when
   applying the cancellation. An intervening command may fill an order,
   reuse an ID or shift a linear-probing bucket.
3. Compare preparing a whole block with staggered probes. Keep this choice
   independent of the hash implementation. Check both ID layouts, same-ID
   reuse across block boundaries, misses, deep queues and taker-only spans.
   Compare with the current ready path before combining any tree changes.

## P2. Interleave independent tree reads

Prototype an internal `find_many` over a stable arena in the
[B-tree](../include/mazesoba/detail/btree.hpp) and
[B+ tree](../include/mazesoba/detail/bplus_tree.hpp). Advance independent
queries one level at a time. Return a slot or `none` in input order for
every key, including duplicates. A B-tree hit may finish at an internal
node. B+ routing uses child maxima and resolves hits in leaves.

Extend the [tree benchmark](../benchmarks/tree.cpp) with widths 4, 8, 16
and 32, with and without child prefetch. The prototype used one million
distinct keys, roughly equal random hits and misses, and scalar node search.
Interleaving 16 paths with four cache-line hints per child reduced B-tree
lookup from 114.9 to 72.5 ns and B+ lookup from 106.2 to 70.1 ns. Check
every lane against `find` on the same tree. Include small trees, empty
trees, skewed queries, both key widths and SIMD search. Keep this helper
private until a caller shows a benefit.

## P3. Commit leaf edits in command order

Add a default-off compile-time policy for sparse prices. Start with
tree-only books. Dense updates, cached best removal and ordinary matching
retain their existing paths. Benchmark against P1 with identical hints.

1. Stage candidate paths for limit prices and possible last-order
   cancellations. Record the tree, side, price, operation and candidate
   leaf. Compare widths 4 and 8. Keep ID checks, crossing, capacity decisions
   and FIFO updates in the existing command loop.
2. At the actual price edit, require a still-valid route for that operation.
   Search the current leaf again. Use the local edit only if occupancy,
   ancestor routing, endpoint caches and leaf links remain valid.
3. Fall back before any speculative write on a mismatch, an internal hit,
   a possible split or underflow, or a B+ maximum change. A full ancestor
   can split even on an existing price. Invalidate remaining plans on the
   affected side before any unplanned mutation, including `pop_best`.
   Never dereference a discarded node ID after arena reuse.

Count local edits, fallback reasons and invalidated paths outside timed
runs. Include repeated edits to one leaf, promoted keys, borrowing, merges,
root changes and competing sides sharing an arena. In the standalone 1M-key
B-tree test, alternating erase and insert cost 140.0 ns per operation.
Walking four paths and repeating ordinary traversals cost 144.3 ns.
Reusing valid leaves in order reduced this to 108.4 ns.

## P4. Evaluate snapshot bulk loading

Benchmark recovery independently of live matching. Compare existing
[`restore`](../include/mazesoba/order_book.hpp) with a builder that groups
adjacent equal prices in [canonical snapshot order](semantics.md#snapshots-and-recovery).
Preserve tied FIFO order when handling descending bids. Build the ID table,
queues, dense bitmap and cached extrema. Start with linked B+ leaves and
child maxima. Evaluate B-tree construction separately because promoted
entries must occur exactly once.

Respect the [shared arena bounds](semantics.md#price-index-pool), including
temporary storage and minimum occupancy in the final nodes. Preserve
validation order, exact error codes and rollback on malformed input.
Compare restore time, peak bytes and replay of the same committed suffix
across policies. Keep the snapshot format and log position contract intact.

## Verification and rollout

- Compare exact events, best prices, live IDs, FIFO order and logical
  snapshots with [the reference model](../tests/reference.hpp) and
  [individual replay](../tests/ready.cpp) across arbitrary partitions.
  Include full books, partial fills, sweeps, rejections, ID reuse and
  cross-policy recovery. Run differential, exhaustive, allocation and
  sanitizer tests for both trees, both ID policies, hybrid on and off and
  all four width combinations.
- [`Storage.ready_partition`](../lean/Mazesoba/Storage/Ready.lean) covers
  the existing schedule. Extend the model to prove P1 hints are inert, P2
  lanes equal scalar lookup and P3 preserves routing for every surviving
  plan. Prove local edits and fallback refine the same transition. For P4,
  recover the [restore and restart guarantees](lean-storage-verification.md#streaming-execution-and-recovery)
  even when physical tree shapes differ. Add the new endpoints to the
  [Lean audit](../lean/Audit.lean). Differential tests cover the C++ boundary.
- Use paired runs on identical inputs. Record compiler flags, CPU, memory
  usage, cycles, cache and branch misses, throughput, P99 and P99.9.
  Require identical observable behavior and zero hot-path allocations.
  Keep a candidate opt-in when the benefit depends on the workload or
  latency regresses. Disabling it must require no snapshot or log migration.
