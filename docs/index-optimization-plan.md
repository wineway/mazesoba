# Order book index optimization plan

Start from [d122856](https://github.com/wineway/mazesoba/tree/d122856d813b89b593b311f335ff0a0353e73e10)
and the [container comparison](containers.md). Measure changes on complete
commands. A faster standalone lookup can still slow down an order book.

## Implementation status

| Phase | Change | Verification |
|---|---|---|
| 1 | [Best-price removal](https://github.com/wineway/mazesoba/commit/2442443394e0b9d411d1b066a2da79f38a80db4d) | Tree repair, bitmap boundaries and paired sweeps |
| 2 | [Ready-command prefetch](https://github.com/wineway/mazesoba/commit/15b0c46b05321a4b9255be38d82767e9d3c09f29) | ID reuse, replay and allocation tests |
| 3 | [Grouped ID policy](https://github.com/wineway/mazesoba/commit/e99bfa88df4e4b8e92cdf147565b8e7ba75a240d) | Scalar, SSE2 and emulated AArch64 NEON lookups, cross-policy snapshot recovery |
| 4 | [Offline replay and comparisons](https://github.com/wineway/mazesoba/commit/c07e0064c69d6ffacef4bc7240c0694508ed89cf) | [Results and reproduction instructions](index-performance.md) |

All four phases are implemented. Linear probing remains the default. Callers
opt into grouped probes and decide when to prefetch. Both small public traces
favored linear probing without hints. Large synthetic workloads showed benefits
from grouping with a backlog. Recheck that choice on production logs for the
target instrument and CPU. The [refinement arguments](semantics.md) are written
in prose. Lean proofs for the index algorithms are scheduled for
[phases 5 and 6](lean-proof-plan.md#phase-5-refine-the-default-implementation).

## Contracts

- Preserve the [matching semantics](semantics.md), public command types, snapshots,
  price and quantity widths, and the existing default template arguments.
- Keep a single owner and synchronous callbacks. Process each command in order.
  The application owns scheduling, persistence, and the committed log position.
- Allocate from the supplied memory resource at construction. No resizing,
  tombstone cleanup, heap allocation, or unbounded accumulation of deferred work
  may be required by the new indexes during matching.
- The same command stream must give identical results, trades, FIFO order, and
  logical snapshots across index policies. A snapshot can change policies on restore.

## Phase 1. Remove a known best price

When the final order at the cached best price leaves, combine deletion and
successor selection. Keep ordinary key deletion for other levels.

- Follow the first or last child of a sparse B+ tree. Skip internal nodes when
  removing a minimum leaves the first leaf sufficiently full and its maximum
  unchanged. Keep separator maxima, leaf links and root contraction correct.
- In a B-tree, remove either outermost entry directly if the leaf can spare
  a key. Reuse the predecessor extraction logic when rebalancing is required.
- In the dense interval, inspect the affected 64-bit word first. Update the
  bitmap hierarchy if it empties. Respect price priority across both sparse
  ranges and the dense interval, including a zero-width interval.
- Exercise both directions, singleton roots, underflow, arbitrary cancellation,
  and changes of range with both tree types and both integer widths.

## Phase 2. Prefetch ready commands

Expose a const, non-throwing hint for the ID table's initial probe. Compute the
address from the ID alone. A later lookup must consult current state, since an
intervening command can insert, cancel, or reuse an ID. Provide a no-op path
where prefetch is unavailable.

Use the hint in benchmarks and an example with an existing backlog. Never
hold a command to wait for more work. Compare disabled prefetch with different
lookahead distances. Include the cost of issuing hints in the measurements.

## Phase 3. Offer a grouped ID index

Append a compile-time choice to the order book. Keep linear probing as the
default. Reserve fixed 64-byte groups of twelve slots with short tags and
an exact overflow count. SIMD on SSE2 and AArch64 NEON should return the
same candidate mask as the portable implementation. Always compare full IDs.

Prove the search stopping rule from the count of live probe paths crossing
each group. Test wraparound, holes before duplicates, reused slots, colliding
hashes, and restore rollback. Compare both policies with the independent model.
Verify the memory bound and zero allocation with the resource locked.

## Phase 4. Evaluate the policies

Run paired trials on one CPU. Record throughput, P99, P99.9, index bytes,
configuration and a checked output digest. Include dense, sparse and mixed
prices, both sweep directions, and cancellation plus insertion at 100,000
and 1,000,000 live orders. Separate the effect of prefetch from the ID layout.

Provide an offline path for ordered, scaled GTC and cancel traces. Keep any
private order data outside the repository. Record the origin and limitations
of any public trace. Evaluate tail behavior on representative order flow
before changing the default policy. Keep the existing memory pool.
