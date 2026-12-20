# Order ID plan for grouped prefetch and optional paging

**Deliver two-stage prefetch for `grouped` first.** It can ship on its own.
Start with spans of at least 32 commands already waiting. Process shorter
spans immediately using the current schedule.
Offer `paged` later for instruments whose live IDs cluster in a small set of
pages and whose replay justifies the extra memory. Keep the existing defaults
of `linear`, `maker_lookup::by_id` and staggered `apply_ready`. All new API
names below are proposals. The measurements come from isolated prototypes.

| Change | Deliverable | Decision before proceeding |
|---|---|---|
| 1. Replay controls | Reproducible ID distributions, span lengths and latency measurements | Can we compare the same commands, hints and maker policy? |
| 2. Grouped prefetch | An opt-in `apply_ready` schedule with two read hints | Enable on queues that show a gain. This release needs no page pool. |
| 3. Paged index | A preallocated directory and page pool with full-capacity grouped fallback | Prove the lookup and space invariants and check the collision cases. |
| 4. Integration | An optional book type, recovery tests and a per-instrument comparison | Select paging only on qualifying workloads. Keep grouped available for rollback. |

## Why this sequence

The [paired baselines](order-id-index-baselines.csv) use an i7-11700T,
CPU 2, GCC 15.2, C++26, `-O3 -DNDEBUG -march=native` and the working tree
based on `e439d0e` with the shared-block fast paths. The table reports
seven shuffled rounds of synthetic traffic, one million order capacity,
64-bit prices and quantities, hybrid B+ tree, width 8,192 and shared blocks.
Times are median ns per command for 512 already available commands per call.
Lower is faster.

| Alternating random cancel and passive post | Grouped, current ready | Grouped, two-stage ready | Paged, two-stage ready | Paged vs grouped, both two-stage | Fallback lookups |
|---|---:|---:|---:|---:|---:|
| Sequential IDs | 93.50 | 53.51 | 52.31 | +2.3% | 0% |
| IDs increment by four | 98.31 | 56.85 | 71.58 | −20.6% | 73.67% |
| Scrambled 64-bit IDs | 92.22 | 53.65 | 67.82 | −20.9% | 99.59% |

Both ready paths prepare SIMD hashes. Changing the grouped schedule raised
throughput by 74.7% on sequential IDs and 71.9% on scrambled IDs, winning
7/7 pairs in each. P99.9 went from 1,143 to 920 ns and 1,030 to 897 ns.
The manual loop that hints before each `apply` gave 56.94 vs 50.54 ns on
sequential IDs. Its 12.7% paging gain belongs to that loop. The proposed
ready API has only a 2.3% paging gain in the same workload.

For sweeps across eight prices, keep `maker_lookup::bucket` on both sides.
With sequential IDs and hints off, grouped took 390.55 ns and paged took
112.55 ns per taker. With scrambled IDs they took 392.65 and 450.12 ns.
Measure replenishment as well. In the sequential add-and-sweep cycle the
same policies took 123.72 and 29.00 ns per command. These tests motivate
the optional strategy. They do not predict a particular instrument's gain.

### Effect of the available span

In a second experiment the timer still covered 512 commands but each
invocation received only the indicated number. Both grouped paths used
SIMD hash preparation. Each row covers seven paired replays per ID
distribution. Wins count rounds with lower time for two-stage prefetch.

| Ready commands | Sequential, ns before → after | Throughput | Wins | Scrambled, ns before → after | Throughput | Wins |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 146.72 → 147.12 | −0.3% | 6/7 | 142.47 → 136.32 | +4.5% | 4/7 |
| 16 | 119.28 → 105.62 | +12.9% | 6/7 | 113.98 → 108.99 | +4.6% | 5/7 |
| 32 | 105.54 → 83.60 | +26.2% | 7/7 | 102.95 → 84.35 | +22.0% | 7/7 |
| 64 | 95.81 → 67.08 | +42.8% | 7/7 | 97.13 → 66.76 | +45.5% | 7/7 |
| 512 | 89.59 → 53.22 | +68.4% | 7/7 | 93.05 → 53.97 | +72.4% | 7/7 |

At eight commands neither hint can fire. The differences there measure
overhead and noise. Start at 32 because it was the shortest tested span
with consistent gains on both ID distributions. Check 17–31 before tuning
the cutover. No batching delay is included.

Paging also depends on span length. At 64 commands, its additional gain
over two-stage grouped was 17.8% for sequential IDs and −10.1% for scrambled
IDs. At 512 the sequential estimate varied from +2.3% to +10.1% between
the two builds. Keep each build's controls paired and use the instrument's
observed mix of span lengths for the final decision.

## 1. Establish replay controls

- Extend [the generator](../benchmarks/workload.hpp) to map ID issuance
  to sequential, stride-four and deterministically scrambled IDs. Apply
  the same one-to-one mapping to every occurrence, including cancellations,
  warmup and cleanup. Check the ID range before multiplying by four.
  Keep the original price stream, FIFO and seed.
  Also replay high-bit source IDs, long-lived orders amid turnover, and
  ordered instrument traces with their original IDs and ready boundaries.
- In [the driver](../benchmarks/order_book.cpp) and
  [profiles](../benchmarks/simd_profiles.hpp), separate the caller's ready
  span from the timer batch. Record ID policy, maker policy, hash mode,
  schedule, both distances, capacity, physical slots, span length and seed.
  The driver currently expects distance 8 for ready profiles. Update that
  check and the CSV reader together. Retain existing command lines.
- Start with individual `apply`, one index hint at 8 and 16, existing
  scalar/SIMD ready, manual 16/8 and two-stage scalar/SIMD ready. Compare
  linear and grouped. Change one variable per comparison. Run grouped
  with `by_id` and `bucket` separately for the maker-fill study.
- Repeat the 512-command prototype control, then test 0, 1, 7/8/9,
  15/16/17, 23/24/25, 31/32/33, 64, 128 and 511/512/513. In the raw
  prototype at length 16 the near stage can hint eight positions but the far
  stage has none. At 64 there are 56 near positions and 48 far positions.
  Only cancellations qualify for the near stage. Record the observed span
  distribution on real input.

Keep throughput and per-command latency passes separate. Charge preparation
and prefetch to the invocation that performs the work. Measure callback
completion and, when timestamps exist, arrival-to-result latency. Compare
replay digests within each ID mapping. Across mappings, normalize IDs before
comparing events. The same mapping must produce the same events and final
FIFO across all policies.

## 2. Add two-stage grouped prefetch

Append `two_stage` to `prefetch_schedule` in
[`types.hpp`](../include/mazesoba/types.hpp). Keep the existing
[ready API](../README.md#applying-ready-commands) and its template defaults.
The intended opt-in call is

```cpp
using namespace mazesoba;
using book = order_book<2, 3, std::uint64_t, std::uint64_t, true,
                        tree_kind::bplus, id_index_kind::grouped>;
// b is a book. The owner already has the immutable span ready.
b.apply_ready<hash_mode::simd, prefetch_schedule::two_stage>(
    ready, on_result, on_trade);
```

In [`order_book.hpp`](../include/mazesoba/order_book.hpp), dispatch at
compile time. Reuse the eight-lane [hash preparation](../include/mazesoba/detail/ready.hpp).
Use three rotating blocks for current, near and far hashes, 192 bytes of
hash storage instead of 128. Prepare each available block once, including
partial tails. Preserve the existing two buffers for the other schedules.

| At command i | Action if the position is inside the supplied span |
|---|---|
| i + 16 | Prefetch the home group for either command type using its prepared hash. |
| i + 8 | For a cancel, inspect one home group and prefetch at most one candidate order node. |
| i | Use the current hash and live book for ordinary execution. Publish all trades, then one result, including for a rejection. |

For the second hint, add a const, non-throwing internal helper to
[`grouped_id_index.hpp`](../include/mazesoba/detail/grouped_id_index.hpp).
Reuse the existing nonzero fingerprint and 12-lane tag mask. Select the
first match only when the mask is nonempty. Skip displaced keys and avoid
probing more groups. A false positive is safe if the chosen slot is live.
The linear control checks a single occupied home bucket and its hash
fragment. Only form an address for a valid slot. Compile away the extra
reads when the target cannot issue prefetch hints.

Only immutable hashes may survive from one command to the next. Drop the
candidate immediately. Recheck full ID equality during normal lookup.
For the proposed schedule, delegate spans below 32 to the existing
staggered path, which uses individual `apply` below eight. Bound each hint
by the supplied span, including the final partial block. Never wait for
another command. The manual helper
in the earlier patch is a useful control. Keep it internal in this release
so callers can opt in with one schedule setting.

This narrows the first cancellation experiment in the
[batch plan](batch-optimization-plan.md#p1-prefetch-cancellation-data).
Defer price-level and FIFO-neighbor prefetch, SIMD page gathers and wider
tag scans. The current SSE2/NEON tag filter and scalar fallback stay intact.

## 3. Implement and test the paged index in isolation

Add `detail/paged_id_index.hpp` with the existing
[pool](../include/mazesoba/detail/pool.hpp) and grouped implementation.
Use the logical capacity `N` to size the index. Stored slot numbers can
exceed `N - 1` under the [block policies](semantics.md#order-blocks).
Use checked 64-bit sizing before any narrowing. The first version uses
the measured full-prefix layout.

| Structure | Sizing rule | Bytes at N = 1,000,000 |
|---|---|---:|
| Page pool | `P = bit_ceil(ceil(2N / 256))` pages of 256 slot IDs and one free-list link | 8,421,376 |
| Directory | `D = 4P` rows of 24 bytes, each with a prefix, page ID, direct count and spill count | 786,432 |
| Grouped fallback | Full `grouped_id_index<>(N, resource)` | 16,777,216 |
| Total | 8,192 pages and 32,768 rows at this capacity | **25,985,024** |

Allocate all three from the supplied PMR resource at construction and expose
the reserved bytes through `memory().id_index`. This costs 24.78 MiB versus
16 MiB for grouped at this capacity. Verify rounding boundaries separately.
Never reduce the logical capacity when all IDs spill.

1. Use `prefix = id >> 8`, `row = prefix & (D - 1)` and `offset = id & 255`.
   A valid page with the same complete prefix owns all IDs with that prefix.
   The offset completes the 64-bit identity. An empty slot on that page
   proves absence. Reserve the sentinel for slot or page numbers only.
2. For a different prefix, use grouped lookup if a page is already owned,
   the row has spills or no page is available. Count **live fallback entries
   per directory row** separately from grouped probe-path overflow counters.
   A row can have a page and spills for different prefixes simultaneously.
3. Lookup is read-only. For a vacant row with zero spills and a free page,
   return a provisional location. Acquire a page only when an order rests.
   Distinguish a direct slot, a new page and a grouped bucket explicitly.
   An accepted insert writes exactly one mapping. Every removal clears
   exactly one mapping before the order slot is released.
4. Release a page on its last direct erase. While spills remain, keep an
   unowned row unassigned. Clear all live slots, counts, ownership and
   grouped state on restore rollback. A recycled page must start empty.
   Defer migration and automatic policy switching.

### Regression case for a residual

Use capacity two, one page and four rows. IDs 0 and 1024 have distinct
prefixes in row zero. ID 1 shares the prefix of ID 0.

| Command | Expected state or event |
|---|---|
| Sell 1 at 100, ID 0 | Row zero owns the page. |
| Sell 1 at 102, ID 1024 | ID 1024 spills. The book is full. |
| Buy 2 at 100, ID 1 | One trade against ID 0 at 100. The page is freed. The residual bid for 1 must spill because ID 1024 is still live. |
| Buy 1 at 99, ID 1 | Return `duplicate_id`. Both live orders remain unchanged. |
| Cancel 1024, then cancel 1 | Both succeed. Row zero is eligible again. |
| Sell 1 at 102, ID 1024 | A new page can be acquired. |

After the trade, capture and restore into each policy. The restored book
may choose a different page owner. Compare all public results and the
logical sequence, then replay the same suffix. The isolated prototype
passed this case under ASan and UBSan with both `by_id` and `bucket`,
scalar and SIMD hashes, and 65 starting offsets for each combination.
Repeat it against the integrated public schedule.

## 4. Integrate, verify and roll out

- Append `id_index_kind::paged`. Extend book constraints, index selection,
  `find`, duplicate detection, `apply_cancel`, `rest`, `unlink_order`,
  `restore` and rollback. Use an index trait for whether a vacancy survives
  maker deletion. **Re-probe a residual after fills for paged and linear.**
  Keep grouped's stable vacancy optimization. Use the ID while the removed
  order is still live, before any slot recycling.
- Support `by_id` first and `bucket` for known makers. Direct entries resolve
  from the live ID. Only fallback entries need a cached grouped bucket.
  Preserve the three-byte encoding and the existing slot probe above
  `2^20` groups. Keep `by_slot` and `home_lane` grouped-only initially.
- For individual paged commands, defer mixing until a grouped probe is
  necessary. For ready commands, pass the original ID and prepared hash.
  Reuse that hash for fallback. Re-evaluate page ownership for each hint
  and execution. A far hint targets the current leaf slot or fallback home
  group, a near hint targets a candidate order. Never retain either address.
- Extend [index tests](../tests/indices.cpp), [ready tests](../tests/ready.cpp),
  [allocation checks](../tests/allocation.cpp), differential, exhaustive
  and restart tests. Compare with [the reference model](../tests/reference.hpp)
  at every boundary. Include zero and maximum IDs, 255/256, page exhaustion,
  identical tag collisions, displaced entries behind holes, immediate ID
  reuse after cancellation or fill, invalid commands, partial fills,
  failed restore followed by valid restore, and arbitrary span splits.
  Cover both trees, hybrid on/off, all four width pairs and supported pools.
  Check constructor failure cleanup and zero allocations with PMR locked.
- Extend [schedule preparation](../lean/Mazesoba/Storage/Schedule.lean)
  and [ready refinement](../lean/Mazesoba/Storage/Ready.lean) for bounded
  candidate reads and inert hints. Model page ownership, spill accounting,
  lookup completeness and disjoint live mappings before claiming paged
  refinement. Include residuals, maker hints and cross-policy restart.
  Register endpoints in [the audit](../lean/Audit.lean). Keep C++ checks
  distinct from proof coverage, including the existing exclusive-block gap.

### Proposed acceptance and rollback

Use these initial engineering targets for review. An instrument's observed
latency and memory budgets govern deployment.

| Decision | Evidence to collect | If the target is missed |
|---|---|---|
| Release two-stage as an option | Exact event, FIFO, recovery and allocation checks. Aim for ≥10% throughput gain over grouped staggered with matching hash mode and ≥6/7 wins on both sequential and scrambled 1M churn at spans 32 and 64. | Retain staggered on affected spans and inspect lead distance and candidate cost. |
| Enable paged for an instrument | Compare to the best grouped configuration under the same maker and ready settings. Aim for ≥10% gain on a representative mix, ≥6/7 wins, and room for the complete fallback allocation. | Keep grouped. Sequential ID issuance alone is insufficient. |
| Protect existing callers | Track individual calls, short spans, sparse prices, both maker sides, fills and cancel/post mixes at 100k and 1M. Investigate throughput losses above 2%, P99 increases above 3% or P99.9 increases above 5%. | Repeat longer on another physical core and compiler. Hold rollout when tail costs exceed the target budget. |

Run the `debug`, `asan`, `release` and `native` CMake and CTest presets,
the benchmark replay checks and `python3 lean/verify.py --clean` for model
changes. Pair shuffled runs on identical inputs and record compiler,
CPU, counters, reserved bytes, per-round throughput, P50, P99 and P99.9.
Count fallback lookups and page exhaustion in a separate untimed replay.
Use queued work and isolated calls at their actual rates.

Switch the schedule back at the next span boundary. To change the index
type, restore a fresh book from a [logical snapshot](semantics.md#snapshots-and-recovery)
and replay from its committed position. Compare the suffix and final book
before cutover. No new snapshot fields or command-log format are required.

### Reading the evidence

The CSV contains 30 paired comparisons from the prototype archive
`mazesoba-paged-simd.zip` and 20 from the additional `spans` experiment.
The latter changed only the driver to split each timer batch before calling
the existing prototype. It measured the raw schedule even on short spans.
Throughput change is `100 × (base_ns / new_ns − 1)`. Wins compare individual
rounds, so their direction can differ from the ratio of the two medians.
`hash-v` and `stagehash-v` use SIMD hash preparation, and `-s` uses scalar
preparation. `stage` uses manual 16/8 prefetch, `plain` here has hints off.
`bucket` means grouped with `maker_lookup::bucket`. The `simd` series varies
only the eight-lane page probe in a batched prefetch loop. The `switch`
series switches tag filtering inside one executable for nine rounds.
Both diagnostic series disable compiler auto-vectorization.
Fallback percentages count timed ID lookups in a separate by-ID replay.
The `span` field describes the available commands per call or hint loop.
It is blank for individual calls without hints.
