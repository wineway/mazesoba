# Faster order cancellation and posting with shared blocks

This report covers `d39d551`, when shared blocks were the default. The
[current comparison](order-blocks.md) explains the return to flat storage.
References to the default budget below describe the automatic shared budget.

The goal was to recover the throughput lost to the flat pool on alternating
cancellations and posts, and retain at least 98% of shared-block throughput
on same-price fills. The shared pool kept eight orders per block and 2.5
usable slots per possible live order, capped at `UINT32_MAX`. The public
API, snapshot format and slot placement rules are unchanged.

## Million-order results

**Both alternating workloads recovered the loss against the previous
flat engine.** The updated shared pool handled 7.71 million commands/s
on the B+ tree and 9.09 million on Hybrid. B+ tree cost fell from 147.4 to
129.6 ns per command, saving 35.6 ns per cancel/post pair. The full B+
book kept its same-price matching speed on both sides. Isolated posting
recovered only 30% of the old gap. In the [secondary tests](#rechecking-the-outliers),
the 80%-occupied Hybrid book lost 3.2–4.3% on same-price takers.
A [five-way comparison](#hybrid-same-price-comparison) confirmed the loss
and measured a 50.8% lead over New Flat for that case.

The FIFO changes also speed up Flat. With both policies on the new
revision, Shared trails Flat by 4.8% on B+ tree cancel/post and 8.2%
on Hybrid. Shared leads the updated Flat by 48.0% for ask-side and 54.5%
for bid-side same-price takers after turnover. Compare both policies on the
instrument's own order flow when cancellations dominate.

The table uses medians of ten runs on CPU 5, in millions of commands/s.
Old Flat is `c75c62e`. Old Shared is `e439d0e`. New Flat and New Shared
use the same updated engine. Wins count paired improvements over Old
Shared. Gap closed is `(New Shared - Old Shared) / (Old Flat - Old Shared)`
when Old Flat led. Each cancel and post counts separately.

| Workload | Old Flat | Old Shared | New Shared | New Flat | vs Old Shared | vs Old Flat | vs New Flat | Wins | Gap closed |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| B+ cancel/post | 7.275 | 6.782 | 7.714 | 8.103 | +13.7% | +6.0% | -4.8% | 10/10 | 189% |
| Hybrid cancel/post | 8.790 | 8.121 | 9.093 | 9.908 | +12.0% | +3.4% | -8.2% | 10/10 | 145% |
| Cancel by ID | 7.691 | 6.962 | 8.388 | 8.989 | +20.5% | +9.1% | -6.7% | 10/10 | 196% |
| Post only | 8.000 | 7.535 | 7.672 | 8.015 | +1.8% | -4.1% | -4.3% | 10/10 | 30% |
| Same price, ask makers | 0.830 | 1.231 | 1.247 | 0.843 | +1.3% | +50.2% | +48.0% | 8/10 | — |
| Same price, bid makers | 0.826 | 1.236 | 1.262 | 0.817 | +2.1% | +52.7% | +54.5% | 9/10 | — |
| Sweep eight prices | 2.397 | 2.062 | 2.132 | 2.402 | +3.4% | -11.1% | -11.2% | 8/10 | 21% |
| Sparse cancel/post | 3.801 | 3.536 | 3.591 | 3.899 | +1.6% | -5.5% | -7.9% | 9/10 | 21% |

### Command latency

The separate latency pass times each command including the clock and
trade callback. Values are medians of per-run percentiles in nanoseconds,
from Old Shared to New Shared. The last column gives all ten runs' range.

| Workload | P50 | P99 | P99.9 | New P99.9 range |
|---|---:|---:|---:|---:|
| B+ cancel/post | 161.5 → 158 | 744.5 → 733.5 | 1,197.5 → 1,091.5 | 1,039–1,615 |
| Hybrid cancel/post | 140 → 132 | 736.5 → 727 | 1,076 → 1,078 | 1,046–1,114 |
| Cancel by ID | 186 → 175 | 792.5 → 782 | 2,057.5 → 2,185.5 | 1,259–2,404 |
| Post only | 143 → 145 | 674.5 → 674 | 837 → 837 | 829–863 |
| Same price, ask makers | 747 → 731 | 1,523 → 1,521 | 12,601.5 → 12,450.5 | 10,264–12,890 |
| Same price, bid makers | 746.5 → 727.5 | 1,529 → 1,522.5 | 12,532.5 → 12,724.5 | 10,238–12,956 |
| Sweep eight prices | 462 → 449 | 1,025 → 1,027.5 | 2,730 → 2,874.5 | 2,127–9,401 |
| Sparse cancel/post | 286 → 282 | 992 → 989 | 9,164 → 9,147 | 7,316–9,238 |

The largest P50 increase was 1.4% for isolated posting. The largest P99
increase was 0.2% on sweeps. P99.9 was more variable. Cancellation rose
6.2% and sweeps rose 5.3%, crossing the 5% threshold for longer checks.
See the [tail study](million-order-tail.md) for background on this host.

### Second physical core

With counters disabled on CPU 6, Old Shared to New Shared throughput
rose 12.0% on B+ cancel/post (6.725 to 7.529 million commands/s),
11.4% on Hybrid (7.934 to 8.842) and 19.8% on cancellation (6.859 to
8.214). Each won 10/10 on both cores. Same-price fills gained 1.3% on
ask makers and 2.0% on bid makers. Isolated posting improved 2.0% and
still trailed Old Flat by 4.4%.

The P99.9 changes varied between cores. CPU 6 cancellation fell 6.6% and
sweeps fell 49.8%, while B+ cancel/post rose from 1,151 to 1,414 ns
(+22.8%). The median of the ten paired percentage changes for B+
cancel/post was -2.0%. The difference between these two summaries
reflects how variable the tail was across rounds. The primary comparison
uses the ratio of medians consistently.

The paired throughput changes below give the smallest, median and largest
improvement over Old Shared. Every alternating and cancellation pair
improved. New Shared also beat Old Flat on both alternating workloads
on CPU 6, by 4.7% on B+ and 3.8% on Hybrid. In all 20 paired rounds
on the two cores, New Shared beat Old Flat and trailed New Flat on each
of those workloads and cancellation by ID. On same-price takers New
Shared beat both flat controls in all 20 rounds for each maker side.

| Workload | CPU 5 min / median / max | CPU 6 min / median / max |
|---|---:|---:|
| B+ cancel/post | +12.7% / +14.1% / +33.7% | +9.9% / +12.1% / +22.3% |
| Hybrid cancel/post | +6.1% / +12.6% / +26.6% | +10.1% / +10.8% / +19.8% |
| Cancel by ID | +17.3% / +20.5% / +22.6% | +17.7% / +19.8% / +22.5% |
| Post only | +0.6% / +1.6% / +2.9% | +0.6% / +1.7% / +3.2% |
| Same price, ask makers | -3.0% / +1.1% / +3.2% | -2.8% / +1.4% / +3.6% |
| Same price, bid makers | -0.5% / +2.6% / +5.3% | -0.9% / +2.2% / +3.1% |
| Sweep eight prices | -10.5% / +2.4% / +9.7% | -6.4% / +3.2% / +22.9% |
| Sparse cancel/post | -4.8% / +1.3% / +2.7% | -0.2% / +2.2% / +3.1% |

### Longer latency checks

The first pass flagged changes above 5% in P99.9. Ten more paired
rounds per core used 2,097,152 timed commands for cancellation and
alternating traffic, and 524,288 eight-price takers for each sweep
direction. Counters were disabled. All P50 and P99 medians improved.
The table gives Old Shared and New Shared P99.9 in nanoseconds.

| Workload | CPU 5 | Change | CPU 6 | Change |
|---|---:|---:|---:|---:|
| B+ cancel/post | 1,304.5 → 1,133 | -13.1% | 1,521 → 1,263 | -17.0% |
| Hybrid cancel/post | 1,087.5 → 1,072 | -1.4% | 1,110.5 → 1,080 | -2.7% |
| Cancel by ID | 2,492.5 → 2,378 | -4.6% | 2,196 → 1,998.5 | -9.0% |
| Sweep, ask makers | 4,915.5 → 3,552.5 | -27.7% | 2,730.5 → 2,821.5 | +3.3% |
| Sweep, bid makers | 2,693.5 → 2,861 | +6.2% | 2,384.5 → 2,583 | +8.3% |

The elevated cancellation and B+ alternating tails did not persist.
For sweeps against bids, throughput rose 2.8% and 2.9%, while the P99.9
increase crossed 5% on both cores.

A second sweep comparison used 1,048,576 takers per round on each
core, with the same binaries and ten new pairs. Each taker consumed
one resting order at each of eight prices.

| Maker side | CPU | Throughput | P50 | P99 | P99.9 (ns) | P99.9 change |
|---|---:|---:|---:|---:|---:|---:|
| Ask | 5 | -7.8% | +9.7% | +8.4% | 3,777.5 → 2,842 | -24.8% |
| Ask | 6 | +2.8% | -4.7% | -2.8% | 2,150 → 1,850.5 | -13.9% |
| Bid | 5 | +0.8% | -1.6% | -2.6% | 2,662 → 2,527 | -5.1% |
| Bid | 6 | +3.3% | -3.5% | -1.9% | 2,057 → 1,767.5 | -14.1% |

The higher P99.9 for bid makers did not recur. The CPU 5 ask results
were sensitive to changes in system load. New Shared won seven rounds
and the median paired change was +1.3%, while the ratio of medians
gave -7.8%. The same two summaries for P99 were +2.3% and +8.4%.

A fresh ten-round repetition used the same binaries and command counts
and a new randomized order. During these runs the median combined
activity on the other logical CPUs was about 0.11 and 0.13 CPU
equivalents, respectively. The first attempt on CPU 5 stopped after
four complete rounds. The table uses only complete ten-round runs.

| Maker side | CPU | Throughput | P50 | P99 | P99.9 (ns) | P99.9 change |
|---|---:|---:|---:|---:|---:|---:|
| Ask | 5 | +5.0% | -4.3% | -1.3% | 3,035 → 2,520 | -17.0% |
| Ask | 6 | +1.4% | -1.5% | -0.9% | 4,761.5 → 3,571.5 | -25.0% |
| Bid | 5 | +3.8% | -3.2% | -0.7% | 2,491 → 2,480.5 | -0.4% |
| Bid | 6 | +3.4% | -3.6% | -1.9% | 3,293 → 4,500 | +36.7% |

The throughput and P99 regressions on CPU 5 did not recur. Bid-side
P99.9 rose on CPU 6. Its paired median change was +2.8%, and individual
New Shared P99.9 estimates ranged from 2,402 to 9,504 ns. This measure
remains sensitive to the run.

### Fixed latency thresholds for sweeps

The diagnostic build records the original command timings. After
both timed passes, it sorts the samples and counts delays above each
threshold. Its sorted P99.9 matched the original selection on every
run. Each side used 2,097,152 sweeps per round and ten pairs per
core. Counts combine those ten rounds and are scaled to one million
commands. P99.9 is the median of run percentiles. Compare the two
versions within this diagnostic build.

| Maker side | CPU | P99.9 (ns) | Over 2 µs | Over 5 µs | Over 10 µs |
|---|---:|---:|---:|---:|---:|
| Ask | 5 | 6,273 → 3,348.5 | 1,492.9 → 1,369.5 | 1,044.1 → 973.5 | 521.2 → 421.3 |
| Ask | 6 | 2,781 → 2,738 | 1,433 → 1,362.1 | 956.1 → 923 | 362.3 → 339.3 |
| Bid | 5 | 2,721.5 → 2,773.5 | 1,293.3 → 1,278.2 | 881.4 → 886.7 | 292.6 → 299.5 |
| Bid | 6 | 2,619 → 2,640 | 1,357 → 1,309.9 | 922.9 → 885.8 | 333.3 → 334.9 |

In a 65,536-command sweep run, P99.9 is the 66th slowest command.
With 2,097,152 samples it is the 2,098th slowest. When around 1,000
commands per million take over 5 µs, even a small change in that count
can move P99.9 across 5 µs. This happened for ask makers on CPU 5.
For bid makers the count over 5 µs rose by 5.3 per million on CPU 5 and
fell by 37.1 on CPU 6. Counts over 10 µs rose slightly for bids on both
cores. The diagnostic provides no consistent improvement for bid tails.

### Throughput counters

Hardware counters covered throughput batches only. Each pair below gives
Old Shared and New Shared per command. Cache misses use Linux's generic
`cache-misses` event.

| Workload | Instructions | Cycles | Branch misses | Cache misses |
|---|---:|---:|---:|---:|
| B+ cancel/post | 373 → 346 | 600 → 530 | 4.20 → 3.99 | 8.59 → 8.14 |
| Hybrid cancel/post | 294 → 266 | 490 → 438 | 3.00 → 2.76 | 8.06 → 7.77 |
| Cancel by ID | 280 → 241 | 582 → 483 | 3.39 → 2.96 | 10.50 → 9.98 |
| Post only | 465 → 448 | 538 → 529 | 4.82 → 4.84 | 6.40 → 5.79 |

### Clock variation

The desktop CPU ran with dynamic frequency scaling and turbo enabled.
Dividing user cycles by elapsed batch nanoseconds estimates the cycles
delivered per nanosecond. Descheduling, kernel time and the small
counter boundary overhead can also affect this estimate. The last
column compares commands per cycle, using the inverse ratio of median
cycles per command. No clock rate was forced.

| CPU 5 workload | Old cycles/ns | New cycles/ns | Commands per cycle |
|---|---:|---:|---:|
| B+ cancel/post | 4.074 | 4.095 | +13.2% |
| Hybrid cancel/post | 3.976 | 3.976 | +11.9% |
| Cancel by ID | 4.046 | 4.056 | +20.4% |
| Post only | 4.050 | 4.057 | +1.7% |
| Same price, ask makers | 4.096 | 4.060 | +2.2% |
| Same price, bid makers | 4.090 | 4.071 | +3.0% |

The main Shared builds delivered a median of 4.056 cycles/ns in the
first two rounds and 4.059 in the last two. The same comparison fell
from 4.103 to 4.000 during the capacity tests and from 3.995 to 3.755
in the 24 additional controls. The latter tests also overlapped
changing load on other cores. These figures cannot distinguish thermal
limits from other effects on clock rate and scheduling.

One-second sampling began partway through the supplementary CPU 6
rechecks and continued through the final sweep diagnostics. It covered
setup and both timing passes. For each CPU, the active frequency estimate
uses the APERF/MPERF ratio times TSC ticks per nanosecond. We kept
intervals of at least 900 ms with at least 80% active time and the
benchmark on that CPU at the end of the interval. Across 1,751 such
intervals, active frequency ranged from 3.470 to 4.460 GHz with a median
of 4.009 GHz. Sampled package temperatures ranged from 51 to 70 °C.
Linux core and package thermal throttle counts stayed at zero on both
CPUs throughout monitoring. These readings cover only the later tests
and cannot rule out frequency changes during the primary comparison.

### Separating the changes

A second ten-round comparison on CPU 5 applied each group of changes to
`e439d0e` independently. Pool includes the aligned array, block allocator
and bitmap. FIFO includes saving the tail when posting, dispatching by
side only for the last cancellation at a level, and removing a known
maker at the head. Each column gives the throughput change against the
unchanged Shared binary in that comparison.

| Workload | Pool only | FIFO only | Both |
|---|---:|---:|---:|
| B+ cancel/post | +4.8% | +3.2% | +13.8% |
| Hybrid cancel/post | +0.8% | -1.2% | +11.5% |
| Cancel by ID | +5.6% | +3.1% | +19.5% |
| Post only | +2.2% | -2.5% | +1.6% |
| Same price, ask makers | +1.3% | +1.0% | +0.9% |

The gains depend on how the changes interact. For example, cancellation
retired 280 instructions per command in the original, 251 with the pool
changes, 303 with the FIFO changes, and 241 with both. The combined result
cannot be assigned to the allocator alone. Early trials also varied with
the set of templates in the driver. All reported results use the complete
benchmark for the standard workloads.

### Cancellation bursts and mixed traffic

Each case starts with one million orders and uses 90% hot prices.
These are separate replay drivers, with the same timing and digest
checks as the main tests. All replacement posts are in the timer.
Each cell gives Old Shared and New Shared in millions of commands/s
and the relative throughput change.

For a burst, cancel *k* orders before placing their *k* replacements.
This regroups the usual 524,288 alternating commands without reordering
the cancellations or the posts within each stream. A one-pair burst has
the same final digest as the corresponding main workload.

For mixed traffic, run eight cancel/post pairs, send a taker for *d*
unit orders and replace all *d* makers, alternating the maker side each
cycle. Time 65,536 cycles after 1,024 warm-up cycles. A taker can cross
prices. These cycles contain 18, 21 or 25 commands, respectively.

| Scenario | B+ tree | Hybrid |
|---|---:|---:|
| Burst, 1 order | 6.851 → 7.586 (+10.7%) | 8.075 → 9.070 (+12.3%) |
| Burst, 8 orders | 7.206 → 7.799 (+8.2%) | 8.523 → 9.586 (+12.5%) |
| Burst, 64 orders | 7.326 → 7.945 (+8.5%) | 8.727 → 9.794 (+12.2%) |
| Burst, 512 orders | 7.294 → 7.919 (+8.6%) | 8.781 → 9.653 (+9.9%) |
| Taker, 1 order | 7.025 → 7.882 (+12.2%) | 8.336 → 9.205 (+10.4%) |
| Taker, 4 orders | 6.511 → 7.241 (+11.2%) | 7.737 → 8.452 (+9.2%) |
| Taker, 8 orders | 6.224 → 6.740 (+8.3%) | 7.401 → 7.987 (+7.9%) |

Across the six mixed cases, the largest P99 increase was 1.3% for the
Hybrid book with eight fills. P99.9 stayed within 2% of the old median
in each mixed case.

### Capacity and occupancy

Each row covers twelve cases. Each capacity was tested at 80%, 95%
and 100% occupancy, with and without an 8,192-tick dense interval,
and with both the default and compact slot budgets. Each case ran
ten paired rounds per core. Each column gives the minimum, median
and maximum throughput change across cases relative to Old Shared.

| Capacity | Workload | CPU 5 | CPU 6 |
|---:|---|---:|---:|
| 100,000 | Cancel/post | -3.1% / +11.8% / +32.3% | +6.1% / +11.2% / +17.5% |
| 100,000 | Cancel by ID | +11.8% / +18.9% / +37.5% | +12.8% / +22.3% / +32.7% |
| 100,000 | Same price | -10.2% / +0.8% / +13.7% | -13.5% / +1.6% / +14.5% |
| 1,000,000 | Cancel/post | -2.1% / +13.4% / +18.8% | +7.1% / +12.6% / +20.4% |
| 1,000,000 | Cancel by ID | +4.0% / +14.2% / +36.5% | +8.7% / +16.1% / +25.8% |
| 1,000,000 | Same price | -15.0% / +1.3% / +11.4% | -12.6% / -1.2% / +13.9% |

The 72 cases per core include 24 cancel/post, 24 cancellation and
24 same-price cases. Across both cores, New Shared improved the
throughput median on 46 of 48 cancel/post and all 48 cancellation
comparisons. Looking at the paired changes instead, every one of
these 96 comparisons had a positive median. The new version won
422 of 480 cancel/post pairs and 463 of 480 cancellation pairs.

For same-price takers the outcome was less consistent. The 100,000-order
cases used 8,192 timed takers after 8,192 warm-up takers, so some reached
replenished levels. The million-order cases used 65,536 timed takers,
all at prices whose original eight makers had been replaced during
turnover. All cases used ask makers. Three cases dropped more than 2%
on both cores, all with Hybrid.

| Capacity | Occupancy | Slot budget | CPU 5 | CPU 6 |
|---:|---:|---|---:|---:|
| 100,000 | 100% | Default | -10.2% | -7.0% |
| 1,000,000 | 80% | Default | -5.3% | -8.4% |
| 1,000,000 | 100% | Compact | -6.7% | -12.6% |

The CPU 6 runs also tracked concurrent work on the rest of the host.
At one million orders, the median paired change for same-price takers
was -0.4% in 40 pairs with both runs below half a CPU of external load,
and -2.4% in 76 pairs with both at or above that level. Four pairs
straddled the boundary. The corresponding cancel/post medians were
+10.6% and +11.6%. This descriptive split includes all occupancies,
widths and slot budgets. It does not establish the cause of a change.

### Additional controls

Six paired rounds on CPU 5 checked 24 more cases. B+ cancel/post gained
10.0%, 1.2% and 11.3% with price/quantity widths of 64/128, 128/64
and 128/128. With grouped IDs, cancel/post and cancellation gained 4.5%
and 0.7%. The B-tree results were +19.4% and +20.6%. Four throughput
comparisons fell below the 98% threshold. Scattered posts lost 9.3%,
compact posts lost 3.7%, partial fills lost 5.9% and sweeps against bids
lost 7.2%. These shorter runs overlapped variable load on another core.

### Rechecking the outliers

Of the 96 secondary cases, 64 crossed at least one review threshold
on either tested core. They comprised 52 capacity cases and 12 controls.
Each ran ten more pairs per core without counters. The same binaries
processed twice as many passive or partial-fill commands, 524,288
eight-price sweeps, or 90,112 same-price takers at one million orders.
At 100,000 orders the longer FIFO run used 32,768 takers. This changes
the fraction of replenished levels in that test. The original results
above retain the shorter workload.

All 19 cancel/post and 18 cancellation cases improved on both cores.
The new binary won 352 of 380 cancel/post pairs and 357 of 360
cancellation pairs. Across 23 same-price cases the median throughput
change was within 0.5% of Old Shared on each core.

**One throughput regression persisted on both cores.** With 800,000
live orders in a million-order Hybrid book using the default budget,
the same-price test fell from 0.922 to 0.883 million takers/s on CPU 5
and from 1.271 to 1.231 million on CPU 6. It won two of ten pairs on
each. After warm-up the takers in this test consume prices outside the
dense interval. At 95% occupancy, the two default-budget FIFO cases
lost 5.7% each on CPU 5 and gained 0.7% on B+ and 0.1% on Hybrid on
CPU 6. Neither repeated the loss across both cores.

The table lists every metric that crossed its threshold on both cores
in the longer runs. No P50 increase exceeded 3% on both. These are
selected stress cases, so the counts do not estimate regression rates
for a random workload.

| Scenario | Metric | CPU 5 | CPU 6 |
|---|---|---:|---:|
| 1M Hybrid, 80% live, same price | Throughput | -4.3% | -3.2% |
| 1M compact B+, 80% live, same price | P99 | 4,105 → 4,518.5 ns (+10.1%) | 1,780.5 → 1,845.5 ns (+3.7%) |
| 100k B+, 80% live, cancel/post | P99.9 | 942 → 1,083 ns (+15.0%) | 424.5 → 477 ns (+12.4%) |
| 1M B+, scattered posts | P99.9 | 7,245 → 7,631 ns (+5.3%) | 7,591.5 → 8,935 ns (+17.7%) |

### Hybrid same-price comparison

This test used the default slot budget, 8,192 dense ticks and a
million-order capacity. Each ask price held eight orders after a
full turnover. The 8,192 warm-up takers exhausted the dense prices.
The next 90,112 takers still consumed the original replacement levels
at every occupancy. CPU 5 ran ten rounds with the two individual changes,
their combination, Old Shared and New Flat in a balanced order.
Rates are millions of takers/s. The first two changes use Old Shared
as the denominator.

| Occupancy | Old Shared | Pool only | FIFO only | New Shared | vs Old Shared | New Flat | vs New Flat |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 80% | 1.308 | +0.6% | -0.7% | 1.269 | -3.0% | 0.841 | +50.8% |
| 95% | 1.265 | +0.2% | -0.7% | 1.257 | -0.6% | 0.835 | +50.6% |
| 100% | 1.240 | +0.7% | +0.4% | 1.243 | +0.2% | 0.829 | +50.0% |

At 80% occupancy New Shared lost all ten rounds against Old Shared.
Neither change on its own reproduced the full effect. The updated
shared book still processed about 50% more same-price takers than
the updated flat book at each occupancy. New Flat led on alternating
cancellations and posts.

At full occupancy, Hybrid same-price P99.9 rose from 10,515.5 to
12,637 ns (+20.2%) in this comparison. The previous ten-pair repeats
at the same length gave -1.0% on CPU 5 and +6.8% on CPU 6. This tail
is a deployment concern even though throughput held up.

### Compiler checks

The first column repeats the main comparison. Two more builds ran
ten paired rounds on CPU 5 without counters. Each percentage compares
New Shared with Old Shared using the same compiler and target. The
host load varied, particularly during the native build's measurements.

| Workload | GCC 15.2 x86-64 | GCC 15.2 native | Clang 21.1 x86-64 |
|---|---:|---:|---:|
| B+ cancel/post | +13.7% | +11.9% | +11.7% |
| Hybrid cancel/post | +12.0% | +21.5% | +7.2% |
| Cancel by ID | +20.5% | +17.7% | +13.7% |
| Post only | +1.8% | +1.4% | +4.1% |
| Same price, ask makers | +1.3% | -0.8% | +4.5% |
| Same price, bid makers | +2.1% | +4.1% | +4.8% |
| Sweep eight prices | +3.4% | +0.1% | -0.1% |
| Sparse cancel/post | +1.6% | +0.2% | +4.3% |

With Clang, New Shared won all ten comparisons on both alternating
workloads and on cancellation. On the native GCC target the corresponding
win counts were eight, ten and nine. These checks used Shared controls only.
The comparisons with Flat above apply to the GCC x86-64 runs.

We repeated all eight workloads on both cores using 1,048,576 passive
commands, 90,112 same-price takers or 524,288 sweeps per round.
Each cell shows the throughput change over ten pairs using the same
compiler and target on both builds. Hardware counters were disabled
in the application.

| Workload | GCC native, CPU 5 | GCC native, CPU 6 | Clang, CPU 5 | Clang, CPU 6 |
|---|---:|---:|---:|---:|
| B+ cancel/post | +12.3% | +11.8% | +12.7% | +11.9% |
| Hybrid cancel/post | +17.3% | +16.9% | +6.7% | +7.2% |
| Cancel by ID | +20.6% | +21.0% | +14.3% | +13.3% |
| Post only | +0.9% | +1.6% | +4.9% | +4.4% |
| Same price, ask makers | +2.9% | +2.7% | +3.8% | +4.6% |
| Same price, bid makers | +3.0% | +4.9% | +4.5% | +5.6% |
| Sweep eight prices | +5.1% | +3.4% | +1.2% | +0.2% |
| Sparse cancel/post | +1.3% | +1.9% | +4.6% | +4.4% |

All 32 throughput comparisons were positive. All stayed within the
latency thresholds in these longer compiler checks. The large native
P99 increases in the shorter run, including 50.9% on ask makers and
52.7% on sweeps, did not repeat.

## Implementation

### Release and cancellation

[The shared pool](../include/mazesoba/detail/order_blocks.hpp) computes
`room = capacity_ - count_` after decrementing the live count. The capacity
here is the physical slot budget. When more than two lanes are available,
there cannot be a pending reservation. One available lane means the pool was full. The
allocator remembers the released slot and leaves its bit occupied. With
two available lanes it flushes an outstanding reservation before reading
the current mask. This order matters when both slots belong to one block.

`release_lane()` reads one mask byte, sets the released bit and writes the
new byte once. Only a block whose ID equals `capacity_ / 8` can have a short
mask. When the budget is divisible by eight that ID lies beyond the array.

| Transition | Partial bitmap | Empty stack |
|---|---|---|
| Partial to partial | Unchanged | Unchanged |
| Full to partial | Set | Unchanged |
| Partial to empty | Reset | Push once using lane zero |
| Full to empty with one usable lane | Unchanged | Push once using lane zero |

[Order removal](../include/mazesoba/order_book.hpp) snapshots the two
FIFO links before releasing a slot. An interior cancellation updates both
neighbours without loading the price level. Only an order with neither
neighbour can retire a level, so cancellation selects a side-specific
price index only in that case. A fully executed maker is already at the
head. Its predecessor is known. The engine still erases the ID before
returning the slot to storage. All storage policies share these changes.

### Acquisition and addressing

- Read the FIFO tail once. If its block has a free lane, use the lowest
  set bit of that same mask byte. A deferred vacancy occupies the only
  available lane in the masks, so a successful tail probe rules it out.
- On a miss, use the reserved slot, the most recently emptied block, the
  next unopened block or the lowest partial block, in that order. Only
  taking the last available lane in a partial block clears its bitmap bit.
- The [bitmap](../include/mazesoba/detail/bitmap.hpp) edits the first word
  directly. A set propagates when the old word was zero and a reset when
  the new word is zero. Higher layers keep their existing early stop.
  The same implementation indexes the dense price range.
- The two block policies now store orders in a single array backed by the
  supplied memory resource, aligned to 64 bytes and rounded up in
  `size_t`. Direct `orders_[slot]` addresses the same order as block
  `slot / 8`, lane `slot % 8`. Eight 32- or 40-byte nodes span 256 or
  320 bytes. The allocator never hands out padding. Empty stack links
  still use the first inactive order in each empty block.

The 64/64 B+ book still occupies 368 bytes, or 608 bytes with Hybrid, on
this build. The default million-order B+ configuration still reserves
140,080,588 bytes through the memory resource, including 80,352,204 bytes
for order storage. Caching just the final mask fits in the old object's
padding. Keeping the block ID as a separate field cost eight more bytes
per book in an earlier trial.

### Correctness checks

The [Lean storage proofs](lean-storage-verification.md#shared-order-blocks)
include the allocator transition equalities, the short mask, byte and
offset bounds, the first-word bitmap edit and both FIFO shortcuts.
The original preflight checks now live in the proof library and
[audit](../lean/Audit.lean).
The proof concerns the executable model. C++ and the model are also
checked against each other on [exported traces](../tests/lean_storage.cpp).

- [Block tests](../tests/order_blocks.cpp) exercise all 510 possible
  hole patterns over final blocks of one to eight lanes, including
  empty blocks, same-block deferred releases, and both order sizes.
- [Allocation tests](../tests/allocation.cpp) reject a maximum-sized
  reservation before allocating memory and check the exact byte count
  and alignment. They also prohibit allocations while matching.
- A separate instrumented replay compared 7,718,592 acquired slots and
  5,308,416 released slots byte for byte against `e439d0e`. At checkpoints
  it compared the empty stack in order, open block count, pending vacancy,
  mask bytes, bitmap words, live FIFO layout and logical digest. The
  default budget saw 4,194,304 cancel/post pairs followed by 589,824 maker
  fills. The high-water mark remained 288,730 blocks and no checkpoint
  had a mixed block. Two more replays used 1,000,000 and 1,000,003 slots,
  with 262,144 pairs each. All observations agreed.

## Original targets

The acceptance criteria used fresh controls. Both alternating workloads
had to reach the original Flat rate and beat the original Shared engine
in at least eight of ten paired rounds. The target for FIFO on either
side, sweeps, sparse and mixed workloads was at least 98% of Shared
throughput. The review thresholds were a 3% increase in P50 or P99
and a 5% increase in P99.9. The latter triggered longer measurements
on two physical cores. Slot placement and memory checks had to agree
exactly.

The reference is a ten-round comparison of `c75c62e` (Flat) and `e439d0e`
(Shared) using the same benchmark driver on an i7-11700T, GCC 15.2,
`-O3 -DNDEBUG -march=x86-64`, CPU 5. Each book held up to one million
orders with 64-bit prices and quantities, linear IDs and no prefetch.
Rates below are medians in millions of commands per second. For the
cancel and post workloads, each passive order had a 90% chance of landing
within 4,096 ticks of the centre on its side. Each FIFO taker consumes
eight unit orders at a single price after the whole book turns over.

| Workload | Flat | Shared | Target relative to Shared |
|---|---:|---:|---|
| Alternating cancel and post, B+ tree | 7.282 | 6.692 | +8.82% to regain parity |
| Alternating cancel and post, Hybrid, width 8,192 | 8.871 | 8.173 | +8.53% to regain parity |
| Random cancellation by ID, B+ tree | 7.717 | 6.973 | +10.66% to regain parity |
| Passive post, B+ tree | 7.997 | 7.530 | +6.21% to regain parity |
| Same-price taker after turnover, ask makers | 0.833 | 1.224 | Keep at least 98% of Shared |
| Same-price taker after turnover, bid makers | 0.824 | 1.231 | Keep at least 98% of Shared |

The 8.1% loss is relative to Flat. Recovering it requires an 8.82% gain
from Shared. On this host the B+ tree budget is **12.1 ns per command**
or **24.2 ns per cancel/post pair**, from 149.4 down to 137.3 ns per
command in the throughput pass. Each cancel and post counts separately.
These costs differ from individually timed P50 latency.

## Paths taken by the original allocator

A separate counting run replayed [the generated inputs](../benchmarks/workload.hpp)
on `e439d0e`. The counters covered only the 524,288 measured commands in
each column, excluding prefill, 8,192 warm-up commands, setup and cleanup.
They tracked each allocation source, the mask state before and after each
release, and whether a bitmap edit visited its first parent. The counts use
the default 2.5 million physical slots. The order, fill and final FIFO
digests matched the uninstrumented runs.

| Event | Alternating, 90% hot | Cancel only, 90% hot | Alternating, sparse |
|---|---:|---:|---:|
| Acquisitions | 262,144 | 0 | 262,144 |
| Tail block hits | 207,663 | 0 | 28,191 |
| Recycled / previously unused blocks | 24,753 / 29,728 | 0 / 0 | 42,136 / 0 |
| Borrow from the lowest partial block | 0 | 0 | 191,817 |
| Releases | 262,144 | 524,288 | 262,144 |
| Full to partial | 100,785 | 108,098 | 180,620 |
| Partial to partial | 136,606 | 365,376 | 39,388 |
| Partial to empty | 24,753 | 50,814 | 42,136 |
| Partial bitmap sets and resets combined | 209,665 | 158,912 | 447,211 |
| Edits that reached an upper bitmap layer | 465 | 0 | 360,777 |

In the 90% hot alternating workload, 79.2% of posts hit the tail block.
The partial-to-partial case covers 69.7% of isolated cancellations and
52.1% of alternating cancellations.
Only 0.22% of hot alternating bitmap edits reach an upper layer. Sparse
traffic borrows on 73.2% of posts. Both distributions appear in the comparison.
These frequencies measure opportunities. They do not establish the cost
of a branch or a memory access.

The `vacancy_` optimization applies only to a physically full
pool. The logical limit prevents that state at the default million-order
budget. With exactly one million physical slots, all 262,144 alternating
posts used the sole vacancy. Extending this rule to arbitrary holes would
change placement. The [turnover study](order-blocks.md#what-changes-after-turnover)
shows why unconditional reuse of the last cancelled slot is risky.

## Reproduction

The [per-round data](order-block-fast-path-results.csv) includes the
controls and the selected implementation. The comparison used Linux,
a Core i7-11700T with SMT and the powersave governor, GCC 15.2 and
64-bit prices and quantities. CPU 5 collected userspace hardware events
in the main comparison. CPU 6 ran without counters. Each suite ran one
binary at a time on a pinned core. The host was shared. During part of
the capacity tests another benchmark was active on a different core.
Within each pair of rounds the first round shuffled the variants for
each case. The second round reversed that order. Cases ran in shuffled
order each round. Timing used the [standard replay](../benchmarks/order_book.cpp).
The tested executable and the CMake Release executable had identical
machine code.

The data uses `churn` for the B+ alternating workload, `hybrid` for the
8,192-tick dense interval, `fifo` and `bid` for same-price takers after
turnover and `sparse` for alternating traffic at 0% hot prices.
`cycles`, `instructions`, `branch_misses` and `cache_misses` are totals
over `ops` timed commands. Empty counter columns indicate the run without
PMU events.

The full comparison also ran the flat profile of `e439d0e`. A sixth
diagnostic build on CPU 5 cached the short block ID as well as the mask.
Its results are excluded from the five published policies. The older
`c75c62e` headers used a compatibility driver with the same generator,
digest and timing loop, using capacity for the missing slot count.
All variants agreed on live orders, fills, and the digest of results,
trades and final FIFO state. The tests checked physical slot budgets
and allocation bytes within each policy.

For a direct old and new Shared comparison, run the following in the
updated checkout. Choose an available CPU and omit `--perf` if counters
are unavailable. Use `--width=8192` for Hybrid. Set `--workload` to
`cancel` or `post` for isolated operations. For the FIFO tests use
`--workload=fifo-churn --ops=65536` and either `--maker=ask` or
`--maker=bid`. The [original block matrix](order-blocks.md#reproduction)
also compares different slot budgets and policies on a single revision.

```sh
out=$(mktemp -d)
git archive e439d0e include | tar -x -C "$out"
for tree in "$out" .; do
    name=before
    if [ "$tree" = . ]; then name=after; fi
    g++ -std=c++26 -g -O3 -DNDEBUG -march=x86-64 -I"$tree/include" \
        benchmarks/order_book.cpp -o "$out/$name"
done
run=0
for pair in 1 2 3 4 5; do
    for name in before after after before; do
        run=$((run + 1))
        "$out/$name" --cpu=5 --perf --orders=1000000 --ops=524288 \
            --width=0 --workload=churn --hit=90 > "$out/$name-$run.csv"
    done
done
```
