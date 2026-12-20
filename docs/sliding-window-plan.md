# Sliding window plan for the hybrid price index

**Measure window coverage on replayed order flow first. Then implement manual
movement before adding automatic tracking.** Every step must preserve price
priority and FIFO order at each price. Keep the [fixed hybrid and tree-only
indexes](../README.md#capacity-and-price-indexes) as baselines and fallbacks.

This proposal builds on [Mazesoba 8152b00](https://github.com/wineway/mazesoba/tree/8152b00836d21669d6d5b5d5071564bf71ebda29).
An [independent model](sliding-window-check.py) checks the migration rules.
Phases P0 through P4 are implemented. The [implementation report](sliding-window.md)
describes the API, proof scope, tests and measurements against the targets below.
The fixed dense range remains the default.

## 1. Layout and memory budget

Give each instrument a fixed-width window of consecutive integer prices.
Move it as the market shifts. Valid orders outside the window can still
rest, match and be cancelled. Each slot covers one unit at the configured
price precision. If the exchange tick spans several units, measure how many
slots remain unused.

| Price range | Bids | Asks |
|---|---|---|
| Below the window | Low bid B+ tree | Low ask B+ tree |
| Inside the window | Shared circular array and bid bitmap | Same array and ask bitmap |
| Above the window | High bid B+ tree | High ask B+ tree |

Reuse the four trees and shared node pool in
[`price_index.hpp`](../include/mazesoba/detail/price_index.hpp). Each side
keeps its own best-price cache. The array stores one 32-bit `level_id` for
all orders at a given price. After each command, at most one side can have
orders at that price, so the two sides can share a physical slot.

| Storage at width 8,192 | Calculation | Bytes |
|---|---|---:|
| Circular array | 8,192 × 4 | 32,768 |
| Two hierarchical bitmaps | 2 × (128 + 2 + 1) × 8 | 2,096 |
| Total for the window | Same layout as the fixed hybrid at this width | **34,864** |

Reuse the preallocated pools. Only the sliding configuration needs extra
metadata, whose size is independent of the window width. At one million
orders with 64-bit prices, verify that the four
[B+ trees](../include/mazesoba/detail/bplus_tree.hpp) still fit the
[shared pool](semantics.md#price-index-pool) budget of 26,954,240 bytes.
Better coverage can reduce tree accesses, but the pool must still hold every
level if all prices fall outside the window. Check `memory()`, `sizeof(book)`
and actual allocations through a guarded memory resource.

## 2. Circular addressing and best prices

Let `L` be the current lower bound, `W` the fixed width, `H = L + (W - 1)`
the inclusive upper bound and `h` the physical slot for price `L`. Route
orders using the current bounds. Only the migration logic reads the target
lower bound `T`.

```text
p < L                     -> low tree
p >= L and p - L >= W     -> high tree
otherwise                 -> slots[(h + (p - L)) mod W]
```

- Compare prices, subtract and check the range in the original 64-bit or
  128-bit price type before narrowing the offset. Compute `h + offset` in
  64 bits. The sum is below `2W`, so at most one subtraction of `W` suffices.
  This works for widths such as 201 and 4,097.
- Compute `H` only for `W > 0` after checking `L <= MAX - (W - 1)`.
  The range may start at zero, but orders at price zero remain invalid.
  Width zero retains the existing behavior with no dense range.
- Moving by `d` positions advances `L` and `h` in the same direction. For
  each price in the overlap, the offset changes by the opposite amount.
  Its physical slot stays put, so the array and bitmaps stay in place.

### Wraparound example

Move the window from `[100, 107]` to `[102, 109]`. Bids rest at 100, 101
and 102. Asks rest at 106 through 109. The first row shows the initial
state. Each subsequent row shows one completed step. Cells show the price
at each occupied slot.

| Window | h | Slot 0 | Slot 1 | Slot 2 | Slot 3 | Slot 4 | Slot 5 | Slot 6 | Slot 7 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 100–107 | 0 | 100 | 101 | 102 | — | — | — | 106 | 107 |
| 101–108 | 1 | 108 | 101 | 102 | — | — | — | 106 | 107 |
| 102–109 | 2 | 108 | 109 | 102 | — | — | — | 106 | 107 |

The best ask is still 106 in the last row. Taking the lowest physical
ask bit would incorrectly fill 108 first. As 100 and 101 leave, clear
their bid bits before setting the ask bits for the incoming prices.

Extend [`bitmap.hpp`](../include/mazesoba/detail/bitmap.hpp) to find the first
or last set bit and visit set bits in order within a half-open physical
range. Mask the boundary words and use the upper layers to skip empty words.

| Operation | Visit order by price |
|---|---|
| Find the best ask or export asks | Low tree → `[h, W)` → `[0, h)` → high tree, each ascending |
| Find the best bid or export bids | High tree → `[0, h)` → `[h, W)` → low tree, each descending |

When the best dense level disappears, start with `reset` and select its
successor in the order above. The current `bitmap::pop_best` assumes that
the physical extremum is the best price. Wraparound breaks that assumption.
Check that `best`, `pop_best` and `visit` agree before optimizing selection
within a single word.

## 3. Move at most one level out and one level in per step

Advance between complete commands. Let `d` be the minimum of the distance
to the target, the first exit distance and the first entry distance.
Compute each price extremum across both sides. Omit missing candidates
because the maximum representable price is itself valid.

| Direction | Target | First exit | First entry |
|---|---|---|---|
| Right, `T > L` | `T - L` | `min(dense) - L + 1` | `min(high trees) - H` |
| Left, `T < L` | `L - T` | `H - max(dense) + 1` | `L - max(low trees)` |

1. Return immediately if the window is already at the target or its width
   is zero. Keep the side, price and `level_id` of each candidate. A tree's
   `best<false>` returns the slot for its lowest price and `best<true>`
   returns the slot for its highest. Read the full price from the level pool.
2. If the entry distance equals `d`, remove the incoming level from its
   source tree and save its `level_id`. Use the tree's endpoint operation
   on the high tree's minimum when moving right or the low tree's maximum
   when moving left.
3. If the exit distance equals `d`, clear the outgoing slot and its bit.
   Insert the level into its side's low tree when moving right or high
   tree when moving left. Return the existing `level_id` from the insertion
   callback. Keep the level, its queue and every order in place.
4. Update the bounds and compute the new `h`. For `d <= W`, add or subtract
   `d` modulo `W`, guarding against unsigned underflow. For `d > W`, the old
   window must be empty, so set the new `h` to zero. Put any incoming level
   at the new right edge when moving right or left edge when moving left.
   Set the bit for its side.
5. If both distances equal `d`, complete both transfers in this step. The
   single owner runs the whole step without user callbacks. The next
   command sees only the completed window.

Stopping at the first change in membership limits each
step to one tree deletion, one tree insertion and bitmap updates for up to
two levels. A simultaneous exit and entry occur exactly `W` price units
apart and reuse the same physical slot. Removing the incoming level first
avoids a temporary increase in tree entries. With only an exit, the total
tree entries still cannot exceed the live level count. Splits, merges and
cache misses can affect latency even with this operation bound.

For example, suppose the window is `[100, 107]`, the lowest dense price
is 104, the lowest price in the high trees is 112 and the target lower
bound is 130. The step takes `min(30, 5, 5) = 5`, moves 104 out and 112 in,
and leaves the window at `[105, 112]`. If many levels lie along the path,
subsequent commands advance the window in steps. Always route by the
current bounds. Even disjoint windows can have live tree entries between
them that must be processed.

With a fixed target and an unchanged set of prices, each level can enter
and leave at most once in a given direction. The window reaches the target
within `2 × live levels + 1` steps. Measure how long it takes to catch up
when prices keep moving. Lag may affect index costs. It must never change
matching results.

## 4. API and automatic tracking

Append an optional policy to the template parameters in
[`order_book.hpp`](../include/mazesoba/order_book.hpp). Preserve existing
calls, defaults and command types. Start with the hybrid B+ tree.
Keep `dense_width` fixed and use `dense_start` as the initial lower bound
in sliding modes.

| Mode | Behavior |
|---|---|
| `fixed` | Keep tree-only and fixed hybrid books free of tracking logic. |
| `manual` | The owner calls `step_toward(target_start)` between commands. Take one step and return the current lower bound, whether the target was reached and the counts of entering and leaving levels. An invalid target returns an error and leaves state unchanged. |
| `adaptive` | Choose the target automatically and use the same operation at most once per successful command. |

### Initial parameters

- **Use the quoted midpoint** as the reference price. Compute
  `mid = bid + (ask - bid) / 2` with integer division. This rounds down
  and avoids overflow from adding the two prices. Pause tracking and
  clear both the pending target and confirmation
  count when either side is empty, the spread exceeds `W / 4` or `W < 4`.
- **Sample every 64 successful commands.** A sweep across several
  levels counts once. Let `q = floor(W / 4)`. Start moving after three
  consecutive samples outside `[L + q, H - q]` on the same side. Reset the
  count inside that interval and restart it on a change of side. A single
  order far from the market cannot directly trigger a move.
- **Center the target window on the midpoint.** Subtract
  `floor(W / 2)` from `mid`, saturating at zero, then
  cap the result at `MAX - (W - 1)`. At width 8,192 the midpoint can move
  about 2,048 price units either way from the center before triggering a
  move. The policy needs no clock or background thread.
- **Keep one pending target** and stop on arrival. At each sample,
  cancel the target and restart confirmation if the desired direction
  reverses. Stop if the desired lower bound already equals `L`. If the
  direction holds and the desired lower bound differs from the target by
  at least `q`, update the target. Stop when two-sided quotes disappear.
  Cancelling a move preserves completed steps. Benchmark the confirmation
  count, sample interval and step budget.
- **Check how well the midpoint tracks the most frequently accessed prices.**
  Compare manual and fixed windows when orders often rest far from the best
  prices. For a one-sided market, the owner can select a manual target
  using an external reference price.

### Matching and recovery

- Use a common command completion point for `apply` and both the short and
  full batch paths of `apply_ready`. Perform maintenance at most once after
  all fills and any residual placement, before the batch result callback.
  Skip rejected commands. Never move the window inside a fill, a queue
  removal or `rest`.
- Change only the price index. Preserve references in `orders_`, `levels_`,
  the ID table, FIFO links and the best-price caches. Assert that both
  cached prices and level slots agree with the index before and after
  migration. Keep matching and migration free of allocations, locks and
  background work.
- [Ready commands](semantics.md#ready-commands) can still precompute order
  ID hashes. Moving the window can invalidate cached ranges, physical slots
  or [candidate leaf paths](batch-optimization-plan.md#p3-commit-leaf-edits-in-command-order)
  across commands. Initially, route each command using the current window
  at execution time. Keep that path available as a fallback.
- [Snapshots](semantics.md#snapshots-and-recovery) continue to store logical
  orders. Pause tracking during restore and rebuild the index using the
  destination's window bounds. Restart sampling on success. On failure,
  restore the empty book and its previous window state. Support recovery
  across fixed, sliding and tree-only configurations. Performance replays
  can separately record the policy parameters and starting state to
  reproduce the exact sequence of moves.

## 5. Implementation phases

**Check coverage before changing the hot path.** Replay one historical
command stream offline and record the accesses that actually reach the
price index. Compare the fraction served by the initial fixed window, a
window that recenters instantly and a window that moves one step at a time.
Use only quotes available at each point in the replay. If immediate
recentering barely improves coverage, revisit the reference price or width
first. If it helps but the sliding window falls behind, investigate the
trigger and migration rate.

| Phase | Work | Acceptance criteria |
|---|---|---|
| P0. Baseline and inputs | Extend [the workload generator](../benchmarks/workload.hpp) or record deterministic traces with drift, jumps, reversals and wide spreads. | Replay the same commands under each policy, check results against the reference model and measure the fixed window's miss rate. |
| P1. Circular index | Implement lookup, deletion and traversal across wraparound with a fixed `h` in `detail/bitmap.hpp` and `detail/price_index.hpp`. | Check every head position for small widths against an ordered map. Measure the overhead of a stationary circular window relative to the fixed array. |
| P2. Manual migration | Test a single step directly before exposing manual mode. | Every level has one location after each step. At most one level enters and one leaves. Verify zero additional allocations and identical cross-boundary sweeps and snapshots. |
| P3. Automatic tracking | Add sampling, confirmation and target updates in [`types.hpp`](../include/mazesoba/types.hpp) and [`order_book.hpp`](../include/mazesoba/order_book.hpp). | Individual calls, replay and different batch partitions produce identical events. Test reversals, pauses on wide spreads and resumption. |
| P4. Evaluation | Compare tree-only, fixed hybrid, stationary circular and adaptive configurations. Measure coverage, migration activity, throughput and latency. | Choose a policy for each instrument based on gains during drift and tail latency. Keep the existing default. |

Extend the [index](../tests/indices.cpp), [order book](../tests/order_book.cpp),
[differential](../tests/differential.cpp), [ready command](../tests/ready.cpp),
[allocation](../tests/allocation.cpp) and [exhaustive](../tests/exhaustive.cpp)
tests.

Model circular addressing and window transitions in Lean's
[`Dense.lean`](../lean/Mazesoba/Storage/Dense.lean) and
[`Price.lean`](../lean/Mazesoba/Storage/Price.lean). Prove that decoding
the index in price order gives the same sequence of rows before and after
migration. The existing proof that fixed offsets preserve order does not
apply directly to physical positions after wraparound.

### Boundary cases and correctness

1. Test widths 0, 1, 2, 63, 64, 65, 201, 4,095, 4,096, 4,097 and 8,192.
   Include the largest 64-bit and 128-bit prices, changes to the upper
   64-bit word, non-power-of-two widths and repeated wraps in both directions.
2. Move by 1, `W - 1`, `W` and much more than `W`. Cover occupied endpoints,
   entries and exits on opposite sides, empty windows with sparse levels
   along the jump path and reversals before reaching the target.
3. Cancel orders at the head, middle and tail of a deep FIFO before and
   after moving its level. Exercise partial fills, sweeps, residual orders,
   full books, ID reuse, rejections, tree splits, merges and root contraction.
4. After every command prefix, compare fill order, prices, quantities,
   results, best bid and ask, FIFO order and logical snapshots against
   the [independent model](../tests/reference.hpp). Test cross-policy
   recovery and rollback on errors between steps of an unfinished move.
5. Replay with the memory resource locked. Verify capacity bounds and zero
   additional allocations. Run Debug, Release, ASan and UBSan builds and
   repeat the tests across compilers.

## 6. Benchmark and deployment criteria

Run paired trials at 100,000 and 1,000,000 live orders, starting with
widths 4,096, 8,192 and 16,384. Fix the compiler flags, CPU, ID policy and
command stream. Alternate configurations. Use the
[existing churn workload](performance.md#order-book-inputs-and-timing)
for a stationary market. Generate drift traces against the reference book
to account for IDs that have already filled or been cancelled. Start with
at least seven rounds per scenario and 1,048,576 timed commands per round.
Include tracking and migration in the timings.

| Scenario | Question |
|---|---|
| Stationary hot prices and uniformly distributed cold prices | How much do circular addressing, split-range bitmap selection and sampling each cost? |
| Hot prices drift steadily out of the initial window | How quickly does coverage recover? What fraction of price index accesses reach the array? |
| Midpoint oscillates around the trigger | How many steps and unnecessary reversals occur per 10,000 commands? |
| Jumps of 1, 10 and 1,000 window widths | Can one step cross a large empty gap? How far does the window lag when many levels occupy the gap? |
| One-sided books, wide spreads, distant orders and consecutive sweeps | Does tracking respond to outliers? Is tail latency acceptable when migration coincides with tree repair? |

Record commands per second, P50, P99, P99.9, P99.99 and maximum latency.
Report latency separately for commands that move the window. Count tree
insertions and deletions, levels entering and leaving, and distance to the
target. Compute array coverage over actual price index accesses. Track
best-price cache hits, cancellations that leave a level occupied and partial
fills that preserve a level separately. The input `--hit` parameter specifies
the probability of drawing a hot price.

**All correctness and allocation checks must pass.** For the first trials,
compare with a fixed hybrid book of the same width. Aim for at most 3%
throughput loss in stationary markets, at least 10% throughput gain in the
target drift workload and at most 5% higher P99.9 latency. Check latency
during migration and time to catch up. Adjust the targets to the instrument's
latency budget. If the results fall short, keep the fixed policy and isolate
the costs of addressing, migration and trigger frequency.

## 7. Scope of the model checks

The [reference script](sliding-window-check.py) compares each step with an
independent rebuild of the entire index. It checks the partition, physical
slots, level IDs and traversal order on both sides. Run it from the repository
root with Python 3 and assertions enabled. It uses only the standard library.

```sh
python3 docs/sliding-window-check.py
```

- For prices 1 through 8, the model enumerated all 1,280 valid uncrossed
  level configurations. It covered widths 1 through 9, every valid start,
  head position and target, for **1,056,000 single steps**. These included
  230,927 simultaneous exits and entries and 20,508 jumps wider than the
  window.
- Across 64-bit and 128-bit price domains and multiple widths, the model
  also checked **1,560 sequences** totaling 25,678 steps. With the set of
  levels held fixed, each step made progress toward the target and each
  sequence finished within the theoretical bound.

These checks cover migration arithmetic and logical order. Python uses
arbitrary-precision integers, lists and linear scans. See the
[Lean proofs](lean-storage-verification.md#sliding-windows) and
[C++ results](sliding-window.md) for the other checks.
