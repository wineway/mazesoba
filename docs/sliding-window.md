# Sliding price windows

**The default is `window_mode::fixed`.** Use a fixed hybrid when a stable
price band already covers most lookups. Try adaptive tracking when the
market drifts away from that band. Use manual steps when the owner has a
better reference or wants to decide which commands can afford maintenance.
A tree-only book remains available for sparse prices.

The [design and acceptance criteria](sliding-window-plan.md) cover the
layout, event distances and deployment thresholds. The [measurements](#measurements)
compare the same command log across policies.

## API

The last two template arguments of `order_book` select `window_mode` and
`tracking_options`. Existing instantiations keep their behavior. Both
sliding modes require `UseHybrid = true`. They work with B+ trees and
B-trees, either ID index, and 64-bit or 128-bit prices and quantities.

```cpp
#include <mazesoba/order_book.hpp>

using namespace mazesoba;
using u64 = std::uint64_t;

template <window_mode Mode, tracking_options Options = tracking_options{}>
using book = order_book<2, 3, u64, u64, true, tree_kind::bplus,
                        id_index_kind::linear, tree_options{}, maker_lookup::by_id,
                        default_order_storage, Mode, Options>;

int main() {
    book<window_mode::manual> quotes({.max_orders = 100'000,
                                      .dense_start = {100}, .dense_width = 8});
    using order = decltype(quotes)::limit_order;
    if (quotes.apply(order{{1}, side::buy, {100}, {5}}).code != status::accepted ||
        quotes.apply(order{{2}, side::sell, {108}, {7}}).code != status::accepted) {
        return 1;
    }
    const auto result = quotes.step_toward({102});
    // Both events are one unit away. The next command sees [101, 108].
    if (result.error != window_error::none || result.start.value != 101 ||
        result.reached || result.entered != 1 || result.left != 1) {
        return 2;
    }

    using automatic = book<window_mode::adaptive, tracking_options{64, 3}>;
    automatic dest({.max_orders = 100'000, .dense_start = {90}, .dense_width = 65});
    if (dest.restore(quotes.capture()) != snapshot_error::none) {
        return 3;
    }
    return dest.window_start().value == 90 && !dest.window_target() ? 0 : 4;
}
```

All prices, including targets, are scaled integers. A target is the **lower
bound** of the desired interval. `window_start()` and `window_width()` expose the
current interval for any hybrid book. `window_policy` and `tracking_policy`
are compile-time constants.

| Operation | Contract |
|---|---|
| `manual.step_toward(price)` | Call once between commands for one step. Inspect `start`, `reached`, `entered` and `left`. Each count is 0 or 1. A later call may use a different target. |
| Invalid target | A nonempty window's inclusive last price must fit. Otherwise `error == window_error::invalid_target` and the entire book stays unchanged. |
| Width zero | All levels use trees. A step does nothing, succeeds without an error and reports arrival only if the target equals the current start. Check width before retrying. |
| `adaptive.window_target()` | Returns an optional pending lower bound. Zero is a valid bound. A missing target means no move is pending, even during a confirmation streak. |
| `capture` and `restore` | Version 1 still records logical orders. Restore uses the destination's current range and head, suspends tracking and resets the clock on success. A failure preserves the previous window and clock. |

Keep the same single owner as for `apply`. Never call maintenance inside a
callback or while visiting the book. A snapshot can be taken during a series
of steps, at any completed command boundary. Moving the index leaves the
logical replay unchanged. To reproduce exact performance, replay the same
policy, initial range, manual targets and prior command history. A logical
snapshot omits the head, clock and target.

## How movement works

For start `L`, width `W` and physical head `h`, the price `p` first passes
the lower and upper checks in its original type. Its cell is
`(h + (p - L)) mod W`. The sum uses 64 bits and at most one subtraction.
Widths such as 201 and 4,097 need no padding. Starting at zero is valid.
Order prices must still be positive.

- Moving right uses the lowest dense price and the lowest upper-tree price.
  Moving left uses the highest dense price and the highest lower-tree price.
  Strictly uncrossed quotes let the first nonempty side supply each extremum.
- Stop at the target or the first membership change, whichever is closer.
  Remove the incoming tree entry before inserting the outgoing one. Clear
  the old slot and side bit before reusing that slot. Overlapping levels
  retain their physical positions. A gap wider than the window can be
  crossed in one step if no live price changes membership along the way.
- Only 32-bit level IDs move. Order nodes, queues, the ID table and both
  best caches stay in place. Debug builds check each cached price and level
  against the index on both sides of a step. The operation can still cause
  tree splits, merges or root contraction.
- The bid and ask bitmaps use opposite traversal orders across the wrap.
  Deleting a known dense best first tries the remaining bits in the same
  word, then searches toward the physical boundary and wraps if needed.
  Empty words are skipped through the bitmap hierarchy.

For a fixed target, positive width and `N` unchanged live prices, the owner
needs at most `2*N + 1` steps. New orders can change the crossing distances.
There is no fixed catch-up time in a moving market.

## Automatic tracking

`tracking_options{64, 3}` samples every 64 **successful commands** and
requires three consecutive outside samples in the same direction. Both
parameters must be positive. The clock advances on acceptance and successful
cancellation, even during a pause. A sweep with multiple fills counts once.
Rejections leave the tracker unchanged.

Let `H = L + W - 1` and `q = W / 4`, rounding down. A missing side, a spread
greater than `q` or `W < 4` clears any streak and pending target immediately.
When neither is present, a countdown lets the engine defer reading the quotes
until the next sample.

The reference price is `bid + (ask - bid) / 2`. A sample in the inclusive
interval `[L + q, H - q]` clears a streak. A confirmed outside sample sets
the target to `mid - W / 2` clamped to `[0, MAX - (W - 1)]`. While moving,
a sample in the same direction updates the target only if it changes by at
least `q`. A reversal cancels the target and can start a new streak on that
sample. Reaching the target or requesting the current start clears it.

Maintenance runs after all fills and any residual placement. It takes at
most one step before returning the result or invoking the ready result
callback. Both the short and prepared paths of `apply_ready` use the same
completion code. No prepared hash reserves a price slot. Each command
routes against the current bounds at execution time.

## Memory and verification

At width 8,192 the 32-bit level-ID array uses 32,768 bytes and the two
hierarchical bitmaps use 2,096 bytes. A million-order 64-bit hybrid book
still reserves 26,954,240 bytes for the four B+ trees together. With linear
IDs the default flat pool reserves 1,000,000 slots and `memory().total()`
is 91,766,320 bytes. The optional shared pool with 2,500,000 slots brings
the total to 140,118,524 bytes. These totals are the same in all three
hybrid modes and exclude the object and allocator overhead. The extra
state for movement is independent of width.

The [allocation test](../tests/allocation.cpp) compared these byte counts
with a guarded PMR resource. It locked the resource before posting one
million distinct prices, migrating and sweeping the full book. Another
locked run covered automatic steps, ready commands, restore and rollback.
Destruction returned all bytes. Movement uses the existing pools without
locks, user callbacks or timers.

| GCC x86-64, 64-bit fields | Flat `sizeof(book)` | Shared `sizeof(book)` | Dense allocation at width 8,192 |
|---|---:|---:|---:|
| Tree only | 240 B | 368 B | 0 B |
| Fixed | 480 B | 608 B | 34,864 B |
| Manual | 488 B | 616 B | 34,864 B |
| Adaptive | 504 B | 632 B | 34,864 B |

The [Lean report](lean-storage-verification.md#sliding-windows) covers
movement, sparse tree edits, bitmap words, level IDs, queue order, cached
best, sampling and the catch-up bound. Independent tests check the C++
implementation against the model.

- [Direct index tests](../tests/window.cpp) independently predict each
  step, reclassify every price and compare traversal and IDs. They cover
  1,056,000 small cases including 230,927 simultaneous transfers and
  20,508 jumps wider than the window. The large cases include both trees,
  non-power-of-two widths, the 64-bit boundary and both maximum prices.
- [Differential](../tests/differential.cpp) and [exhaustive](../tests/exhaustive.cpp)
  tests compare results, fills, best prices, ID lookups and FIFO snapshots
  with the independent reference at command boundaries. They cover manual
  reversals, automatic steps, recovery between policies and rejected inputs.
- [Ready spans](../tests/ready.cpp) exercise short tails, scalar and SIMD
  preparation, and both prefetch schedules. The [book tests](../tests/order_book.cpp)
  include pending movement across a failed restore, clock rollback,
  saturating targets, a deep queue and a sweep across the physical wrap.
- GCC Debug and GCC with ASan, UBSan and leak detection passed 10 tests
  each. GCC Release, GCC with `-march=native` and Clang 21 Release passed
  13 each, including the [benchmark checks](../tests/window_benchmark.py).
  All five configurations emitted identical 43,916-record window traces.
  Valgrind found no errors or leaks in the Release window exporter.

## Measurements

These measurements used shared blocks with the automatic slot budget for
every window policy. The benchmark now uses [flat storage](order-blocks.md)
by default. The [commands](#commands) include a build with the original
storage policy.

On this host adaptive tracking helped most during sustained drift. At
a capacity of one million orders and width 8,192, it served 609,319 of
609,349 price-index calls in the array. The fixed range
served 73,545. The active cohort consisted of 8,192 orders. The rest of
the inventory stayed well away from the quotes. Throughput changed from 15.07 to 20.95
million commands/s. Across seven paired rounds the median gain was
+39.02% and P99.9 changed by -3.51%. The same parameters cost
throughput in a market that repeatedly reversed near the trigger.

The [complete CSV](sliding-window-results.csv) contains 476 policy results
from 113 cases. It includes the seven individual throughput and P99.9 values
per policy, other latency quantiles, memory, coverage, moves and hardware
counters. The test used GCC 15.2 at `-O3 -DNDEBUG -std=c++26 -g`, CPU 5 on
an i7-11700T, frequency scaling enabled. Core and package thermal throttle
counts stayed at zero at case boundaries. Frequency and scheduling still
varied. These are single-host observations.

### Stationary costs and drift

Each change compares a policy with fixed at the same width. Compute a
ratio for each pair, then take the median. The [plan](sliding-window-plan.md#6-benchmark-and-deployment-criteria)
sets the following initial thresholds. All six drift cases ran faster in every
round. Five met both criteria. At 100k and width 8,192 the paired P99.9
increase reached 5.30%. If 5% is a hard limit, use the wider 16,384
range for this input or retain fixed until local replay confirms a fit.

| Test | Throughput target | Cases passing | P99.9 increase ≤5% |
|---|---|---:|---:|
| Hot cancellations and posts | At most 3% loss | 6/6 | 6/6 |
| Uniform cold prices | At most 3% loss | 6/6 | 6/6 |
| Steady drift | At least 10% gain | 6/6 | 5/6 |

The manual column measures a stationary circular index at head zero.
Adaptive adds the clock, confirmation and movement. Neither policy moved
in the hot or cold tests.

| Orders | Width | Hot manual | Hot adaptive | Hot P99.9 | Cold adaptive | Cold P99.9 |
|---|---:|---:|---:|---:|---:|---:|
| 100k | 4,096 | +0.25% | -1.84% | -5.13% | +0.32% | +1.19% |
| 100k | 8,192 | +0.50% | -1.85% | -4.41% | -1.70% | -0.79% |
| 100k | 16,384 | +0.52% | -0.69% | -1.62% | +1.70% | -1.32% |
| 1M | 4,096 | -0.23% | -0.68% | +0.47% | -0.31% | +0.02% |
| 1M | 8,192 | -0.55% | +0.11% | +0.57% | -0.32% | +0.28% |
| 1M | 16,384 | -0.33% | -0.93% | -0.47% | -0.27% | +0.24% |

Drift rates are in millions of commands per second. The latencies are in ns.

| Orders | Width | Array coverage | Rate | Rate change | P99.9 | P99.9 change | Faster rounds |
|---|---:|---:|---:|---:|---:|---:|---:|
| 100k | 4,096 | 5.8% → 84.4% | 18.53 → 25.64 | +37.21% | 304 → 260 | -16.40% | 7/7 |
| 100k | 8,192 | 12.1% → 99.996% | 19.66 → 30.51 | +55.66% | 302 → 315 | +5.30% | 7/7 |
| 100k | 16,384 | 24.6% → 100.0% | 20.75 → 30.64 | +47.31% | 348 → 319 | -7.74% | 7/7 |
| 1M | 4,096 | 5.8% → 84.3% | 14.83 → 18.79 | +26.49% | 714 → 698 | -2.52% | 7/7 |
| 1M | 8,192 | 12.1% → 99.995% | 15.07 → 20.95 | +39.02% | 713 → 688 | -3.51% | 7/7 |
| 1M | 16,384 | 24.6% → 100.0% | 15.69 → 20.83 | +33.15% | 711 → 689 | -2.96% | 7/7 |

The implementation first skips quote reads while idle between samples.
It tries the same word when removing a dense best and gets the nearest
migration candidate from the first nonempty side in price order. A final
change kept `track_quotes` out of line. GCC could then inline the countdown
without pulling the migration path into every successful completion.
At 100k and width 8,192, adaptive churn went from
266.7 to 256.8 retired instructions per command,
versus 250.9 for manual and 249.0 for fixed in the final run.
The paired throughput change against fixed went from -4.72% in the
earlier build to -1.85% in the final build. These are separate builds,
so code placement and CPU variation can affect the size of the change.

### One million orders at width 8,192

All four policies use the same deterministic command stream within a row.
The manual index stays at the starting price. P99.9 compares fixed with
adaptive. Rates use millions of commands per second.

| Workload | Tree | Fixed | Manual | Adaptive | Rate change | P99.9 (ns) | P99.9 change |
|---|---:|---:|---:|---:|---:|---:|---:|
| `churn` | 7.63 | 8.93 | 8.93 | 8.93 | +0.11% | 1,067 → 1,068 | +0.57% |
| `cold` | 3.57 | 3.60 | 3.60 | 3.58 | -0.32% | 9,037 → 9,073 | +0.28% |
| `wide` | 7.66 | 8.20 | 8.21 | 8.19 | -0.04% | 1,077 → 1,098 | -0.19% |
| `one` | 7.89 | 9.45 | 9.34 | 9.20 | -2.70% | 1,044 → 1,056 | +0.86% |
| `drift` | 13.95 | 15.07 | 15.13 | 20.95 | +39.02% | 713 → 688 | -3.51% |
| `sweeps` | 11.71 | 11.95 | 11.81 | 15.00 | +23.27% | 752 → 727 | -3.21% |
| `oscillate` | 12.44 | 20.90 | 20.50 | 17.25 | -17.41% | 691 → 699 | +0.87% |
| `jump1` | 12.94 | 16.50 | 16.40 | 20.04 | +21.99% | 701 → 687 | -2.28% |
| `jump10` | 12.94 | 16.38 | 16.38 | 19.99 | +22.15% | 701 → 685 | -2.14% |
| `jump1000` | 13.00 | 16.43 | 16.50 | 20.15 | +22.37% | 700 → 686 | -1.86% |
| `packed` | 13.00 | 16.10 | 16.21 | 19.31 | +19.69% | 700 → 685 | -2.29% |

The next table includes only workloads with movement. `Lag` is the
largest remaining price distance immediately after a step. `Catch-up`
is the longest completed target interval in commands. The latency columns
refer only to commands that actually moved the window, in ns.

| Workload | Array | Moves | In / out | Lag | Catch-up | P50 | P99 | P99.9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `drift` | 99.995% | 45 | 30 / 0 | 2,060 | 6 | 145 | 831 | 831 |
| `sweeps` | 100.0% | 16 | 0 / 0 | 0 | 1 | 286 | 740 | 740 |
| `oscillate` | 88.5% | 44,520 | 43,147 / 0 | 4,095 | 39 | 120 | 379 | 740 |
| `jump1` | 99.0% | 6,891 | 6,863 / 0 | 5,120 | 288 | 128 | 541 | 777 |
| `jump10` | 99.0% | 6,891 | 6,863 / 0 | 5,120 | 288 | 128 | 549 | 781 |
| `jump1000` | 99.0% | 6,891 | 6,863 / 0 | 5,120 | 288 | 128 | 559 | 802 |
| `packed` | 92.1% | 8,049 | 6,350 / 1,718 | 11,695 | 351 | 138 | 565 | 800 |

- **Price distance.** The ten-width and thousand-width jumps each used
  28 single steps longer than one window. They reached the same
  maximum catch-up time of 288 commands. The packed ten-width jump
  needed up to 351 commands, including 47 simultaneous transfers
  over the timed stream. The empty part of a gap is cheap. The live
  levels near the destination limit the rest of the move.
- **Width.** In the million-order drift case a 4,096-wide range needed
  26,526 moves and up to 875 commands per completed target.
  Doubling width cut this to 45 moves and 6 commands. For the
  45 moving commands, P99.9 equals the maximum in each round.
- **Reversals.** At one million orders the oscillating midpoint caused
  424.6 moves and 13.1 reversals per 10,000 commands. Fixed served
  all index calls in the array. Adaptive coverage fell to 88.5%. At
  100k the paired throughput change was -22.82% and P99.9 changed by
  +61.74%. Keep a fixed window for this pattern.

### Sampling, step budget and input prefetch

These 100k controls use width 8,192. Each cell in the first three
columns after the policy is a paired throughput change against fixed
within that experiment. `Interval / confirmations` counts successful
commands and consecutive samples. Slower settings used a separate
executable with its own fixed baseline.

| Policy | Drift | Oscillate | Packed | Oscillation moves | Oscillation P99.9 | Packed catch-up |
|---|---:|---:|---:|---:|---:|---:|
| 64 / 3 | +55.53% | -23.23% | +26.27% | 44,579 | +59.13% | 357 |
| 8 / 3 | +49.98% | -11.51% | +24.40% | 19,550 | +32.54% | 38 |
| 64 / 1 | +55.35% | -10.28% | +28.65% | 27,967 | +39.67% | 119 |
| Manual every command | +28.37% | -33.82% | +8.92% | 44,579 | +76.27% | 357 |
| Manual every fourth | +27.21% | -37.31% | +6.12% | 45,207 | +68.07% | 2,913 |
| 64 / 3, second build | +56.37% | -23.56% | +28.12% | 44,579 | +64.29% | 357 |
| 128 / 3 | +56.95% | -31.07% | +24.26% | 28,905 | +58.56% | 722 |
| 64 / 8 | +52.35% | -10.74% | +23.22% | 0 | +5.88% | 937 |

Extending confirmation to eight samples eliminated moves in this
oscillation trace. The tracker still needed to check quotes during a
streak. It used 363.0 instructions per command against
324.9 for fixed.
Limiting manual service to one command in four stretched packed
catch-up from 357 to 2,913 commands. Manual pacing includes
the external owner's observation cost.

A separate input control prefetched the command 16 records ahead. At
100k with sustained drift, fixed and adaptive P99.9 changed from
302 and 315 ns to 166 and 118 ns respectively.
The engine does not assume access to future commands. Use a ready
stream to test this effect with the intended input layout and CPU.

### Deployment limits

The 5% P99.9 limit held in 52 of 66 main comparisons.
The following rows exceeded it. The last column uses a separate pair
with input prefetch enabled for both policies. A dash indicates that
there were no moves or no matching control.

| Capacity / width / workload | Rate change | P99.9 (ns) | P99.9 change | Move P99.9 (ns) | With prefetch |
|---|---:|---:|---:|---:|---:|
| 100k / 8,192 / `drift` | +55.66% | 302 → 315 | +5.30% | 534 | -28.66% |
| 100k / 4,096 / `jump1` | +24.20% | 266 → 326 | +28.57% | 363 | +4.58% |
| 100k / 8,192 / `jump1` | +28.40% | 292 → 345 | +17.85% | 303 | +4.61% |
| 100k / 4,096 / `jump10` | +22.60% | 238 → 323 | +35.71% | 302 | +5.33% |
| 100k / 8,192 / `jump10` | +29.64% | 290 → 347 | +17.73% | 316 | +3.21% |
| 100k / 16,384 / `jump10` | +37.56% | 293 → 322 | +7.85% | 282 | +5.26% |
| 100k / 4,096 / `jump1000` | +21.49% | 270 → 330 | +23.33% | 401 | +5.92% |
| 100k / 8,192 / `jump1000` | +29.77% | 310 → 349 | +12.58% | 298 | +1.94% |
| 100k / 16,384 / `jump1000` | +37.61% | 285 → 315 | +7.09% | 290 | +3.92% |
| 100k / 4,096 / `oscillate` | -22.39% | 116 → 184 | +58.62% | 227 | +62.50% |
| 100k / 8,192 / `oscillate` | -22.82% | 115 → 187 | +61.74% | 230 | +68.70% |
| 100k / 16,384 / `oscillate` | -21.18% | 115 → 187 | +63.48% | 234 | +62.50% |
| 100k / 4,096 / `packed` | +19.55% | 290 → 331 | +14.14% | 460 | +11.92% |
| 100k / 8,192 / `packed` | +26.59% | 287 → 324 | +12.80% | 340 | +9.03% |

In the twelve 100k jump cases, 10 exceeded the tail threshold without
input prefetch and 6 exceeded it with the hint. The command stream,
result digest and movement counts were identical between each control
and its main run. A change in the reported tail can reflect input delivery
as well as index maintenance. The controls do not assign a cause to any
individual outlier.

One-sided and wide-spread books never moved. For a one-sided book at
100k and width 16,384, throughput still fell by 3.05%.

Use the fixed policy for a stable active band, frequent reversals or
strict tails that fail this test. For drift, try width 8,192 with
64 / 3 first. Widen it if the price path frequently crosses occupied
edges and the extra memory fits. Use manual movement if two-sided
quotes are unreliable, or if the owner can set a better reference.
Confirm each choice with representative trades, cancellations and
recovery on the deployment CPU.

## Historical coverage

The [offline scan](../benchmarks/window_coverage.py) used two existing
[ITCH extracts](index-performance.md#reproduce-the-public-traces) before the
hot path was changed. Both logs contain visible adds and full deletes. They
exclude fills, replacements and partial cancellations. Peak live counts
were 17 for ALLT and 7 for UDOW. These are coverage examples for short
two-sided quote lifetimes.

The first order price supplies the initial center. No future quotes are
used. `Instant` recenters after each command with two quotes. `Gated` also
enforces the spread and width tests. Both hold position when paused.
`Adaptive` uses 64/3 and the one-step bound. `One confirmation` uses 64/1.
The cells are **dense hits out of actual price-index calls**, independent
of elapsed time.

| Symbol | Width | Calls | Usable quotes | Fixed | Instant | Gated | Adaptive | One confirmation |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| ALLT | 4,096 | 1,754 | 10,251 | 24 | 1,064 | 935 | 896 | 918 |
| ALLT | 8,192 | 1,754 | 10,529 | 510 | 1,719 | 1,529 | 1,473 | 1,505 |
| ALLT | 16,384 | 1,754 | 11,000 | 1,438 | 1,753 | 1,722 | 1,716 | 1,716 |
| ALLT | 32,768 | 1,754 | 11,557 | 1,754 | 1,754 | 1,754 | 1,754 | 1,754 |
| UDOW | 4,096 | 16,615 | 0 | 2 | 1,604 | 2 | 2 | 2 |
| UDOW | 8,192 | 16,615 | 0 | 2 | 13,378 | 2 | 2 | 2 |
| UDOW | 16,384 | 16,615 | 1,113 | 2 | 13,379 | 16,609 | 2 | 16,420 |
| UDOW | 32,768 | 16,615 | 10,946 | 2 | 14,602 | 16,609 | 2 | 16,422 |

ALLT at 8,192 grew from 29.1% to 84.0% coverage in three moves. Its
11,733 commands include 4,989 best-price cache hits and 4,990 cancellations
that kept the level occupied. UDOW's 16,615 commands all touched the index.
At width 8,192 its spread never passed the gate. At 16,384 repeated quote
interruptions prevented three consecutive confirmations, even with a sample
every eight commands. One confirmation produced 98.8% coverage in five
moves. A wider fixed range or a manual external reference can also work
when the midpoint is rarely usable.

## Method and reproduction

The [paired driver](../benchmarks/window.cpp) generates the input once.
Each policy replays it twice on a fresh book. One pass times the whole
stream and optionally reads grouped user-space hardware counters. The
second times each command with `steady_clock` and records the window
position after the stop timestamp. Both include all fills, result digest
updates, tracking and migration. Construction, warmup, final FIFO traversal,
reference replay and sorting samples are outside the timers. The clock
overhead is included in the per-command observations.

An independent [ordered-map and FIFO model](../benchmarks/window_reference.hpp)
checks the digest of each result, trade and final order. It reconstructs the
index calls before each move, checks both sides for intervening prices and
counts entries and exits. The driver rejects invalid workloads and verifies
equal trajectories across rounds. The [matrix script](../benchmarks/window_matrix.py)
compares historical trajectories and counts with the offline scan. Synthetic
throughput logs are separate from the prefix-by-prefix correctness checks.

### Inputs

The [generator](../benchmarks/window_workload.hpp) starts a synthetic book
near `2^30`. A run includes 8,192 warmup commands after initial placement
and 1,048,576 timed commands. `orders` is the live capacity. Repricing,
sweeps and jumps can temporarily lower the live count. The different
widths of the jump, spread and oscillation tests deliberately scale their
price paths with the window. Compare policies within one case.

| Name | Input |
|---|---|
| `churn`, `cold` | Existing alternating random cancellations and posts. Churn draws 90% within 4,096 units of the center on each side. Cold uses only the uniform distant band. |
| `one`, `wide` | Reflect asks to bids, or move both sides away by one quarter width. Both should disable movement. |
| `drift` | Reprice 8,192 orders in rotation. The reference center advances one unit per 16 cancel/post pairs. Half-spreads range from 280 to 1,815 units. |
| `oscillate` | A cohort of 64 orders alternates just inside and outside the trigger, switching sides of the center. Each transition withdraws and rebuilds the cohort. |
| `jump1`, `jump10`, `jump1000` | A cohort of 2,048 orders jumps back and forth by 1, 10 or 1,000 widths. Retire the old cohort before adding the next. |
| `packed` | The ten-width jump with intermediate levels on the trailing side of the new market. |
| `sweeps` | Rolling guard quotes, one partial fill and one eight-level sweep per 14 commands. |

The moving cohorts and sweeps keep the rest of the inventory far from
the quotes. A million-order drift test measures a small active region
with a large live ID table and level pool. It does not reprice a million
distinct active quotes each cycle. Historical logs run in full from empty
with their original lengths, no warmup and capacity 64.

### Reading the CSV

- `tree` is B+ tree only. `fixed` is the ordinary hybrid of the requested
  width. `manual` is a stationary circular index at head zero. `adaptive`
  uses the same circular index with the default tracker. All use 64-bit
  prices and quantities, scalar B+ nodes, linear IDs, shared blocks and
  the automatic shared slot budget. Every pair uses the same pinned logical CPU.
- `main`, `tracking`, `input` and `tuning` label different experiments.
  The tracking controls change the interval to 8, the confirmation count
  to 1 or use a manual owner running the sampled policy with a service
  slot every command (`pace1`) or every fourth command (`pace4`). The latter
  two include the owner's quote reads. The input control prefetches only
  the input record 16 commands ahead in both measured passes. It covers
  churn and drift at both capacities, plus oscillations and all jump
  variants at 100k. The tuning build adds `sample128` (128 / 3) and
  `confirm8` (64 / 8) with its own fixed and adaptive baselines.
- Every odd round shuffles policy order. The next round runs the reverse
  order. Reported rates and latency quantiles are medians of seven rounds.
  `paired_ops_per_s_pct` and `paired_p999_pct` are the medians of the
  seven within-round ratios relative to fixed, expressed as percentage
  changes. They can differ from a ratio of the displayed medians.
  `wins` counts rounds with higher throughput than fixed. Times are ns.
  The `max` columns are medians of round maxima. Raw CSVs retain every
  observation at round granularity.
- `accesses` counts one `get_or_insert` per noncached rest and one
  `erase` or `pop_best` when a level disappears. `dense` counts these
  operations in the current range. The successor lookup belongs to the
  removal. `cache_hits`, `kept_cancels`, `partial_fills` and `kept_fills`
  bypass the price index. `hot_pct` is a generator input. Actual coverage
  is `dense / accesses`.
- `tree_inserts` and `tree_deletes` count sparse level births and deaths
  from commands. Add `left` to insertions and `entered` to deletions for
  totals including migration. `both` counts simultaneous transfers.
  `jumps` counts single steps wider than the window. `reversals` counts
  changes in the direction of successive moves.
- `lag_sum` and `lag_max` measure remaining price distance after actual
  moves. `longest` counts consecutive moving commands until arrival or
  interruption. `catchup_sum` and `catchup_max` count observed commands
  from each target's first appearance through arrival, including service
  gaps and excluding confirmation time. A changed or cancelled target
  ends the interval. `retargets`, `stopped` and `pending` record changes,
  cancellations and an unfinished target at the end. Divide the sum by
  `arrivals` for the mean over completed targets.
- `move_*` covers only the `moves` commands that changed the start. A
  zero with no moves denotes an empty sample. Fewer than 1,000 moves
  make the nearest-rank P99.9 equal to the sample maximum. Rare pauses
  and scheduling noise can dominate these tails.

### Commands

The C++ tests do not need Lean. To run the additional checks, put
[Lean 4.19.0 and Lake](lean-verification.md#reproduce) on `PATH`.

```sh
for preset in debug release asan; do
  cmake --preset "$preset"
  cmake --build --preset "$preset" -j 3
  ctest --preset "$preset" --output-on-failure
done
python3 docs/sliding-window-check.py
python3 lean/verify.py --clean
```

Use an available logical CPU. Drop `--perf` if the OS cannot provide
the full nonmultiplexed counter group. The first command runs just
one case. For historical inputs, [extract the two CSVs](index-performance.md#reproduce-the-public-traces)
or omit the trace flags. The matrix keeps one file per completed case.
`--resume` reuses files keyed by executable, arguments and trace bytes.

```sh
build/release/mazesoba_window_bench --cpu=5 --orders=1000000 --width=8192 \
  --workload=drift --rounds=7 --ops=1048576 --perf
python3 benchmarks/window_coverage.py build/ALLT.csv
python3 benchmarks/window_coverage.py build/UDOW.csv
python3 benchmarks/window_matrix.py --cpu=5 --perf --controls \
  --trace=build/UDOW.csv --trace=build/ALLT.csv --raw build/window-raw \
  > build/window-results.csv

cmake --build --preset release --target mazesoba_window_tuning
python3 benchmarks/window_matrix.py --cpu=5 --perf --tuning --width 8192 \
  --workload churn drift oscillate packed --raw build/window-tuning \
  > build/window-tuning.csv

{ cat build/window-results.csv; tail -n +2 build/window-tuning.csv; } \
  > build/sliding-window-results.csv
```

To reproduce the storage settings in the published CSV, build the same
drivers with the shared profile and pass the corresponding binary to
`window_matrix.py` with `--exe`. Use a separate output directory for each
storage policy. The `order_slots` column identifies the reservation.

```sh
c++ -std=c++26 -O3 -g -DNDEBUG -Iinclude -DMAZESOBA_BENCH_PROFILE=shared_blocks \
  benchmarks/window.cpp -o build/window-shared
c++ -std=c++26 -O3 -g -DNDEBUG -Iinclude -DMAZESOBA_BENCH_PROFILE=shared_blocks \
  -DMAZESOBA_WINDOW_TUNING benchmarks/window.cpp -o build/window-shared-tuning
```
