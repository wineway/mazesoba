# Why P99.9 reached 9 microseconds at one million orders

**The dominant delay on this i7-11700T was a stall in the shared memory
path.** The original benchmark reproduced a median P99.9 of 9.151 us.
In a separate probe, 94.4% of commands taking 9 to 10 us spent most of
their cycles stalled with a demand load outstanding after a last-level
cache (L3) miss. Independent loads on a second physical core stalled at
the same time. These pauses closely tracked changes in the processor's
uncore frequency, the clock for logic shared across cores.

A larger book exposes more commands to this delay. Shortening a tree
search can improve average throughput while leaving a roughly 9 us
pause on a single load. The [cross-core test](#check-another-physical-core-at-the-same-instant)
isolates the shared pause. The [frequency experiment](#link-the-pauses-to-uncore-frequency)
shows why the tail varies between runs and where the evidence stops.

## Reproduce the original symptom

The [earlier 112 runs](simd-tail-results.csv) saw the same high tail across
two trees, two instruction sets and both scalar and SIMD node search. This
investigation uses the same [generated churn](../benchmarks/workload.hpp)
with a fresh book for the latency pass. All quantities are one. Each pair
cancels a shuffled live ID and posts a passive limit with a new ID. No
order crosses the spread. There are no trades, journal writes or coroutine
suspensions in this workload.

The [original measurement loop](../benchmarks/order_book.cpp) gave these
medians of 14 per-run percentiles, seven each on CPUs 5 and 6. Every row
uses B+, linear IDs, 64-bit prices and quantities, no dense range, no
prefetch and no hardware sampling. The [control CSV](million-tail-controls.csv)
also keeps the separate load sampling runs.

| Live orders | Reserved bytes | P50 ns | P99 ns | P99.9 ns | Range of P99.9 ns |
|---:|---:|---:|---:|---:|---:|
| 100,000 | 9,595,904 | 128 | 225.5 | 674 | 591-709 |
| 1,000,000 | 91,728,384 | 279 | 998.5 | 9,151 | 8,911-9,246 |

The 100k book's reservation fits within the 16 MiB shared L3. The 1M
book reserves over five times that capacity. Actual residency depends on
which lines the workload touches and what else is running.

**Why P99.9 jumps.** Each pass warms up for 8,192 commands and times
524,288 commands. Nearest-rank P99.9 is the 525th slowest observation.
It exceeds 5 us exactly when at least 525 commands exceed 5 us. Even
1,000 such delays leave P99 below that threshold. A modest change in
the number of stalls can move P99.9 between two widely separated bands.

## Separate expensive commands from slow loads

The [prior repeat test](simd-performance.md#a-tail-latency-caveat) found
that only 24 of 5,487 slow command positions repeated across eight passes.
A deterministic split or hash probe sequence was a poor explanation.
Two independent measurements tested the memory hypothesis.

1. **Sample loads in the original executable.** Intel PEBS recorded 693
   loads with weights above 20,000 cycles across 14 million-order runs,
   including 214 reported as RAM hits and 368 as line fill buffer hits.
   At 100,000 orders only three samples cleared that threshold. PEBS spans
   the whole process, including prefill and both passes. The counts provide
   corroboration only. The [perf memory documentation](https://man7.org/linux/man-pages/man1/perf-mem.1.html)
   describes the weight as load use latency, which includes pipeline delay.
2. **Read counters around individual commands.** The
   [diagnostic probe](../benchmarks/tail_probe.cpp) uses the same input and
   [result digest](../benchmarks/digest.hpp). It brackets each pair of
   steady-clock reads with six counters. Counter deltas include clock and
   probe overhead. Compare commands within this probe. Use the original
   executable for latency figures.

We classified a command as an **L3 stall** only when all four conditions held.

- Wall time exceeded 5,000 ns.
- The thread recorded zero kernel cycles.
- User reference cycles covered at least 90% of wall time at the 1.392 GHz
  TSC rate reported by CPUID leaf `0x15`.
- `CYCLE_ACTIVITY.STALLS_L3_MISS` covered at least 80% of user core cycles.

This event counts stalled cycles with an outstanding demand load that
missed L3. It can overlap other causes of stalls. The separate
`MEM_LOAD_RETIRED.L3_MISS` event counts retired loads that missed L3. Both encodings
come from Intel's [Rocket Lake event definitions](https://github.com/intel/perfmon/blob/fb294c22fb5b34cb19fe22650a21a76e5f4ffe60/RKL/events/rocketlake_core.json)
for [family 6 model A7](https://github.com/intel/perfmon/blob/fb294c22fb5b34cb19fe22650a21a76e5f4ffe60/mapfile.csv#L127).

## How much of the tail this explains

For the 1M B+ book, 5,223 of 5,534 commands in the 9 to 10 us band
(94.4%) met the four conditions. The number of retired L3 misses per
command barely changed. The cost of waiting for a miss did.

![Histogram of commands over 5 us with large L3 stall peaks near 9 and 12 us](million-tail.svg)

The [histogram](million-tail-histogram.csv) pools all 12,104 observations
above 5 us across 14 B+ passes without frequency polling. Each bin starts at
`from_ns`. The last includes everything from 16 us onward. The [per-run
probe data](million-tail-probe.csv) retain all outliers in the percentiles.

| B+ time band | Observations | Instructions | User cycles | L3 stall cycles | Retired L3 misses | Observations with kernel cycles |
|---|---:|---:|---:|---:|---:|---:|
| Under 1 us | 7,265,944 | 806 | 1,324 | 510 | 2 | 417 |
| 9 to under 10 us | 5,534 | 812 | 37,331 | 36,353 | 2 | 4 |
| 12 to under 13 us | 2,843 | 809 | 49,430 | 48,433 | 2.25 | 10 |

Observation counts are totals. The four counter columns are medians of
per-run medians, with cycles rounded to the nearest integer. This explains
fractional values for integer counts. The bands include every command in
their time range, irrespective of the classification. The ratio of the two
cycle columns reaches 97.4% at 9 us and 98.0% at 12 us.

| Probe without frequency reads | Median count over 5 us | Median L3 stall count | P99.9 ns | L3 stalls among the top 525 per pass | P99.9 ns of remaining samples |
|---|---:|---:|---:|---:|---:|
| 100k B+ | 137.5 | 7 | 743.5 | 86 / 7,350 | 742.5 |
| 1M B+ | 871.5 | 767.5 | 9,268 | 6,278 / 7,350 | 1,148 |
| 1M B-tree | 896.5 | 793 | 9,301 | 6,318 / 7,350 | 1,161 |

The last column recomputes the percentile after excluding qualifying
stalls to show how strongly they affect the rank. This calculation gives
no estimate of an achievable speedup. The published P99.9 includes the
entire population.

- The B+ probe classified 10,480 of 12,104 slow commands. Raising the
  cycle threshold from 80% to 95% still classified 10,383. At 100k,
  only 86 of 2,018 slow commands met the original conditions.
- All 140 main probe passes had zero minor and major page faults in the timed
  loop. Nine of the 14 unpolled 1M B+ passes had zero context switches.
  Every one of those passes still had P99.9 above 9 us.
- The classifier covers 85.4% of the slowest 525 commands per 1M B+ pass
  when pooled. The exact command at the percentile qualified in 10 of
  14 runs. Round 6 on CPU 6 had only 479 qualifying stalls but 759
  commands over 5 us. Other delays matter too.

### Check the 311 unclassified commands

Of the remaining 311 B+ commands taking 9 to 10 us, four had kernel
cycles and 76 had too few user reference cycles to account for 90% of
wall time. The other 231 stayed in user space but fell below the L3
stall cutoff. The same wall duration can have several causes.

We ran [14 additional B+ passes](million-tail-loads.csv), replacing the
retired miss counter with `CYCLE_ACTIVITY.STALLS_MEM_ANY`. This counts
stalled cycles with any load outstanding. The probe now reads both stall
counters on the **same command**. With the same wall time, kernel and
reference-cycle checks, 4,855 of 4,917 observations in the 9 to 10 us
band (98.7%) met the broader load-stall test. Of these, 4,667 also met
the L3 test and 188 passed only the broader test. One of the other 62
had kernel cycles, 58 had low reference counts and three met neither
stall threshold. These are independent trials. They cannot classify
individual commands retroactively.

## Reproduce the stall with one load

The probe also walks a random permutation of 64-byte cache lines. Each
timed operation follows **one** dependent pointer using a 32-bit array
index. The two processes use independent buffers and seeds.

| One-load control | Median P50 ns | Median P99.9 ns | Total L3 stalls | L3 stalls per pass, median |
|---|---:|---:|---:|---:|
| 16 KiB | 13 | 25 | 0 | 0 |
| 128 MiB | 87 | 716 | 5,161 | 359.5 |

The larger walk showed 1,752 observations in the 9 to 10 us band and 1,166
in the 12 to 13 us band. Each band had a median of one retired L3 miss.
One load reproduces the delay. The book's several random accesses expose
more commands to it, pushing the number of slow commands past 525.

### Check another physical core at the same instant

We synchronized two pinned processes after prefill, then compared their
steady-clock intervals within the common recording span. We trimmed 100 us
from each end so both shifted controls use the same eligible intervals.
The second process always ran the 128 MiB walk. A match requires a positive
time overlap with a classified stall on the second CPU.

| First process and selected intervals | Concurrent | Shift first by -100 us | Shift first by +100 us | Median absolute end gap |
|---|---:|---:|---:|---:|
| Independent 128 MiB walk, L3 stalls | 2,060 / 2,089 | 83 / 2,089 | 87 / 2,089 | 4 ns |
| 1M B+ book, L3 stalls | 2,011 / 2,043 | 80 / 2,043 | 71 / 2,043 | 110 ns |
| 1M B+ book, **all** 9 to 10 us commands | 1,048 / 1,092 | 30 / 1,092 | 42 / 1,092 | 116 ns |

The [paired trials](million-tail-pairs.csv) alternate the book between
CPUs 5 and 6. Counts pool seven pairs and end gaps are medians of per-pair
medians. The last row selects the book command by time alone. Even then,
96.0% coincide with an independent stall, versus 2.7% and 3.8% in
the shifted controls. This localizes the dominant pause to a shared
resource beyond the individual core. The book can still have work left
after its load completes.

## Link the pauses to uncore frequency

Linux exposes the package's [current uncore frequency](https://docs.kernel.org/admin-guide/pm/intel_uncore_frequency_scaling.html)
in `current_freq_khz`. A separate set of passes reads it between commands,
starting a new window when the read finishes. After the first command
ending at or beyond the target interval, the probe samples again.
A change means the two endpoint values differ. A stall window contains
at least one qualifying L3 stall. The last incomplete window is omitted.

| Book and target | Change in a stall window | Change in other windows | Five windows earlier | Five windows later | Median P99.9 ns |
|---|---:|---:|---:|---:|---:|
| 1M B+, 30 us | 4,599 / 4,668 (98.5%) | 1,420 / 103,132 (1.4%) | 5.6% | 5.1% | 2,520 |
| 1M B-tree, 30 us | 4,559 / 4,632 (98.4%) | 1,381 / 106,079 (1.3%) | 5.9% | 5.9% | 2,508.5 |
| 1M B+, 250 us | 4,349 / 5,888 (73.9%) | 449 / 7,243 (6.2%) | 38.3% | 36.9% | 9,143.5 |

The [window counts](million-tail-windows.csv) include two checks for
coincidence. First, circularly shifting the frequency sequence within each
run preserves its overall change rate. Second, restricting both classes
to windows lasting 30 to under 31 us controls for a slow command extending
the window. For B+ the latter comparison gives 3,123 / 3,153 (99.0%) with
a stall versus 1,134 / 102,084 (1.1%) without one.

Direction also separates the two peaks. In B+ windows targeting 30 us
with exactly one classified stall, the endpoint was higher for 2,074 of
2,104 stalls in the 9 to 10 us band. It was lower for 2,037 of 2,071 in
the 12 to 13 us band.

**The frequency reader changes the experiment.** With no frequency reads,
the B+ probe saw a median of 767.5 stalls per run. Polling every 30 us
reduced this to 334. At 250 us it saw 583.5 and reproduced the high
P99.9. A longer window can hide multiple changes that cancel. These
measurements establish a strong temporal association and leave open
whether a frequency change itself or a common power-management action
causes the pause. No clock or power limits were changed.

## Implications for deployment

1. Keep the complete latency distribution, including outliers. Report the
   count above 5 us alongside P99.9 and the number of timed commands.
   Compare policies with identical placement, power settings and sampling.
2. Test on the target machine. Record the CPU model, active cores, shared
   cache size, power policy and the actual order distribution. CPU affinity
   alone left these shared stalls visible here.
3. On a dedicated host with approved frequency controls, compare the
   normal uncore range against a fixed supported frequency, then restore
   the original range and repeat. Randomize trials, hold workload and
   core settings constant, and measure both latency and power. Use the
   ordinary benchmark for timing and separate diagnostic runs for counter
   attribution. A reduction and return of both peaks would help distinguish
   an uncore clock effect from a coincident platform event.

## Reproduction

The [diagnostic source](https://github.com/wineway/mazesoba/tree/6d2c777d55a3239b9307c344957d16e0c02b1120)
shares the result digest with the existing benchmark. With the flags below,
the control's executable `.text` section matched the
[earlier SIMD benchmark](https://github.com/wineway/mazesoba/tree/07bdc600a8387e2c8eed0833bc75ed5c0fe19125)
byte for byte. The order book headers and policy defaults are unchanged.

The test host on 2026-12-19 used an Intel Core i7-11700T, SMT enabled,
Linux 7.3.8-arch1-1, GCC 15.2, perf 7.0.14 and Python 3.14. CPUs 5 and 6
are separate physical cores on the same package. CPUs 13 and 14 are their
respective SMT siblings. The host used `intel_pstate`, the `powersave`
governor, `balance_performance` and an uncore range of 800 to 3,900 MHz.
The test pinned only its own processes. The host was shared.

Run from the repository root. The ordinary benchmark also works on other
CPUs with suitable compiler flags. The diagnostic checks the CPU model
before programming the two raw events. For other processors, port the
event definitions and recheck their semantics first.

```sh
mkdir -p build/tail
flags="-std=c++26 -O3 -g -DNDEBUG -march=x86-64-v3 -Iinclude"
g++ $flags -DMAZESOBA_BENCH_PROFILE=control benchmarks/order_book.cpp -o build/tail/control
g++ $flags benchmarks/tail_probe.cpp -o build/tail/tail_probe
g++ $flags -DMAZESOBA_TAIL_ALL_LOADS benchmarks/tail_probe.cpp -o build/tail/loads
build/tail/control --cpu=5 --orders=1000000 --width=0 --hit=0 --ops=524288

perf list --details cycle_activity.stalls_l3_miss mem_load_retired.l3_miss cycle_activity.stalls_mem_any
cat /sys/devices/system/cpu/cpu{5,6}/topology/thread_siblings_list
uncore=/sys/devices/system/cpu/intel_uncore_frequency/package_00_die_00/current_freq_khz
python3 benchmarks/tail_study.py --bench build/tail/control --probe build/tail/tail_probe \
    --load-probe build/tail/loads --cpus 5 6 --rounds 7 --uncore "$uncore" --pebs \
    --out build/tail/results
```

The [runner](../benchmarks/tail_study.py) uses only the Python standard
library. It shuffles controls within each round with seed `12423`, then
shuffles probe cases with seed `0x5a17`. Each is a fresh process. Pass
`--keep-samples` with a new output directory to retain per-command CSVs
under `raw/` (about 3.6 GiB). Omit `--uncore` to skip frequency reads,
`--pebs` to skip load sampling or `--load-probe` to skip the supplemental
passes. For a single raw trace, run
`build/tail/tail_probe 5 1000000 > build/tail/commands.csv`.
The first line contains the digest, TSC rate, page faults and context
switches. The next line names the columns. The runner verifies the
command results and final FIFO digest against the original benchmark.
Every 1M book here produced `14181582806244847451`.

In the probe CSV, `100000` and `1000000` select B+, and `btree` uses
one million orders. The individual walks are `small` and `large`.
`pair` runs two large walks. `cross` runs a book alongside the large
walk labeled `peer`. A zero `interval_us` disables frequency reads.
`bound` and `strict` count qualifying stalls at 80% and 95% respectively.
`top525_bound` counts qualifying stalls in the last 525 ranks, breaking
duration ties by command position. `other_p999_ns` uses the remaining
samples after removing all `bound` commands.

The probe needs access to per-thread user and kernel cycle counting,
raw events and userspace RDPMC. It uses a pinned
[Linux perf group](https://man7.org/linux/man-pages/man2/perf_event_open.2.html),
checks the mmap sequence, offset and counter width and rejects multiplexing.
It preallocates output storage and emits CSV after timing. The PEBS
control uses `perf record -e cpu/mem-loads,ldlat=4096/Pu -c 1 -W -d`
and `perf script -F weight,data_src`. An unsampled baseline row has zero
PEBS counts by construction.
