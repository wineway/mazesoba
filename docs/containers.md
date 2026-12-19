# Container benchmarks for the matching engine

The tables record the [d122856 baseline](https://github.com/wineway/mazesoba/tree/d122856d813b89b593b311f335ff0a0353e73e10).
The [updated measurements](index-performance.md#container-measurements) include
`mazesoba.grouped_id_index` and known-extremum deletion for native price drains.
Use the baseline revision to reproduce the tables on this page.

**Keep the hybrid price index when prices cluster in a known interval.**
With 4,096 live prices inside an 8,192-price interval, replacing a random level
took 4.04 ns with the hybrid B+ tree and 114.43 ns with the standalone B+ tree.
With half the possible prices in the interval, the hybrid still handled 1.87 times
as many replacements per second.

**Prioritize the ID table for further testing.** At 100,000
sequential IDs, a Boost map with extra capacity processed 2.65 times as many
replacements per second as Mazesoba. A [longer test](#why-reserving-extra-space-is-insufficient)
found an allocation after 120 million replacements. The book requires zero
allocator requests during matching. A useful next experiment is to test
grouped probes against the current linear probing while preserving fixed storage
and full ID checks.

This report compares single-threaded data structures on one CPU. A replacement
is one erase followed by one insert. All times are in nanoseconds unless marked.
Tables show medians from seven trials. Lower times are better. See the
[308-case CSV](container-results.csv) for individual runs, hardware counters
and memory measurements, and [reproduction instructions](#reproduce) for the exact build.

## Order ID lookup and replacement

All implementations map a 64-bit ID to a 32-bit slot. The libraries use
[Boost `unordered_flat_map`](https://github.com/boostorg/unordered/blob/boost-1.90.0/include/boost/unordered/unordered_flat_map.hpp),
[Abseil `flat_hash_map`](https://abseil.io/docs/cpp/guides/container) and
[Folly `F14FastMap`](https://github.com/meta/folly/blob/v2026.01.05.00/folly/container/F14Map.h).
F14 selects inline value storage for this 16-byte pair. The library maps call
`reserve(N)` or `reserve(2N)` as indicated. Mazesoba sizes its 8-byte buckets
to the next power of two at or above `2N`. Equal reserve requests can yield
different bucket counts and memory footprints.

For 100,000 sequential IDs, `hit` returns a slot and `resolve` also reads the
order quantity. P99, P99.9, end bytes, allocations and operations over 100 us
refer to the 524,288 replacements per trial. The byte counts exclude the
3,200,000-byte order array common to all candidates.

| Index | Hit | Miss | Resolve | Replace | P99 | P99.9 | End bytes | Allocations | Over 100 us |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Mazesoba | 7.24 | 11.12 | 9.15 | 36.40 | 103 | 134 | 2,097,152 | 0 | 0 |
| Boost | 3.80 | 2.51 | 8.62 | 23.04 | 75 | 145 | 2,097,152 | 5 | 5 |
| Abseil | 3.76 | 5.14 | 7.61 | 49.12 | 89 | 117 | 2,228,232 | 0 | 9 |
| Folly | 5.21 | 4.17 | 10.01 | 24.93 | 73 | 105 | 4,194,304 | 0 | 0 |
| Boost (2N) | 4.20 | 2.44 | 8.75 | 13.75 | 49 | 138 | 4,194,304 | 0 | 0 |
| Abseil (2N) | 3.98 | 3.47 | 7.85 | 22.45 | 58 | 111 | 4,456,456 | 0 | 0 |
| Folly (2N) | 5.19 | 3.98 | 12.28 | 27.16 | 107 | 465 | 8,388,608 | 0 | 0 |

The [native table](../include/mazesoba/detail/id_index.hpp) stores a tag and
slot in each bucket. A hit requires a second load to compare the full ID in
the order record. That load also brings the quantity into cache. Against
Folly, Mazesoba was slower at returning the slot but faster at returning the
quantity. The external maps keep the full key with the slot.

For the same replacement workload the native table incurred 2.52 branch
mispredictions per pair. Boost recorded 0.37 with `reserve(N)` and 0.02 with
`reserve(2N)`. The latter used twice as much index memory as Mazesoba.
The counters include hashing, probing, deletion and the shared record write.
They cannot isolate the contribution of each step.

### Sensitivity to key pattern and size

These are replacement times for the standard `reserve(N)` cases. With a
million live IDs, Boost used 32 MiB and Mazesoba used 16 MiB for the index.
The smaller allocation alone did not yield faster replacements.

| Live IDs | Input | Mazesoba | Boost | Abseil | Folly |
|---:|---|---:|---:|---:|---:|
| 10,000 | sequential | 25.43 | 10.68 | 30.56 | 36.70 |
| 10,000 | scrambled | 26.18 | 13.66 | 31.84 | 30.70 |
| 100,000 | sequential | 36.40 | 23.04 | 49.12 | 24.93 |
| 100,000 | scrambled | 36.77 | 36.90 | 50.34 | 22.52 |
| 1,000,000 | sequential | 88.45 | 44.17 | 59.25 | 83.54 |
| 1,000,000 | scrambled | 87.70 | 44.15 | 59.23 | 84.17 |

### Why reserving extra space is insufficient

The slowest 0.1% of 524,288 replacements cover hundreds of operations. A few
very slow operations can therefore be invisible at P99.9.

- With 100,000 sequential IDs, Boost at `reserve(N)` made five allocator
  requests per trial and peaked at 4 MiB during replacement. Its per-trial
  maximum latency had a median of 901 us. Boost [reduces the insertion
  threshold after certain erases](https://github.com/boostorg/unordered/blob/boost-1.90.0/include/boost/unordered/detail/foa/core.hpp#L2260-L2269).
  Its [rehash path](https://github.com/boostorg/unordered/blob/boost-1.90.0/include/boost/unordered/detail/foa/core.hpp#L2119-L2133)
  can allocate new storage at a fixed live count.
- Boost at `reserve(2N)` made no requests in the seven short runs. The
  [separate reserve probe](../benchmarks/containers/reserve.cpp) started with
  IDs 0 through 99,999 and repeatedly replaced a random ID with a new sequential
  ID. At replacement **120,219,879** the bucket count fell from 245,759 to
  122,879. During the transition the map requested a new 2 MiB allocation
  while it still held 4 MiB. A second replay with the default allocator
  reproduced the same bucket count change. This position depends on the
  version and input stream.
- Abseil at `reserve(N)` made zero allocator requests during replacement,
  yet each trial included eight or nine operations over 100 us. Its median
  trial maximum was 912 us. A separate untimed GCC coverage replay of the
  first 100,000-ID sequential trace counted nine calls to the
  [in-place tombstone cleanup](https://github.com/abseil/abseil-cpp/blob/20260107.0/absl/container/internal/raw_hash_set.cc#L1572-L1625)
  with capacity fixed at 131,071. The probe confirms this path ran. It cannot
  attribute individual latency samples to particular calls.
- Folly at `reserve(N)` used 4 MiB, had the lowest replacement P99.9 among
  the standard reserve cases, and showed zero allocations in this trace.
  A finite trace cannot establish an allocation guarantee for all command
  sequences. CPU scheduling can also contribute to extreme latencies.

## Ordered price levels

### Sparse 64-bit and 128-bit prices

Each case has **100,000 distinct prices**. `Existing` requests an already
present level through the insertion API. `Scan` is time per emitted slot.
`Drain` is time per best-price removal. P99, end bytes and allocation counts
refer to the 16,384 random replacements.

| Bits | Index | Hit | Miss | Existing | Replace | Scan | Drain | P99 | End bytes | Allocations |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 64 | Mazesoba B+ tree | 69.45 | 68.84 | 71.83 | 190.14 | 0.53 | 26.05 | 260 | 2,698,752 | 0 |
| 64 | Mazesoba B-tree | 68.92 | 71.35 | 73.45 | 195.63 | 1.42 | 24.92 | 287 | 3,415,040 | 0 |
| 64 | Abseil B-tree | 69.55 | 67.63 | 67.67 | 190.56 | 1.32 | 13.78 | 331 | 2,228,224 | 2,254 |
| 64 | Boost map | 124.76 | 118.90 | 121.13 | 284.80 | 7.11 | 25.14 | 391 | 4,000,000 | 16,384 |
| 64 | Boost flat map | 90.56 | 88.87 | 91.65 | 27,641.59 | 0.39 | 30,819.50 | 59,354 | 1,600,000 | 0 |
| 64 | Folly sorted vector | 87.46 | 87.70 | 91.93 | 47,132.50 | 0.38 | 45,509.14 | 95,111 | 1,600,000 | 0 |
| 128 | Mazesoba B+ tree | 73.46 | 73.79 | 73.61 | 187.68 | 0.69 | 25.15 | 268 | 4,523,520 | 0 |
| 128 | Mazesoba B-tree | 80.27 | 76.59 | 78.48 | 194.47 | 1.38 | 24.85 | 278 | 5,122,560 | 0 |
| 128 | Abseil B-tree | 127.35 | 122.11 | 127.77 | 322.57 | 2.28 | 17.23 | 490 | 4,617,488 | 5,034 |
| 128 | Boost map | 146.24 | 135.48 | 79.80 | 259.25 | 8.03 | 27.39 | 379 | 6,400,000 | 16,384 |
| 128 | Boost flat map | 103.00 | 103.67 | 108.58 | 59,768.67 | 0.58 | 61,575.17 | 126,899 | 3,200,000 | 0 |
| 128 | Folly sorted vector | 104.97 | 103.99 | 106.32 | 62,197.17 | 0.57 | 62,878.87 | 126,737 | 3,200,000 | 0 |

- With 64-bit prices, the Mazesoba B+ tree and `absl::btree_map` differed by
  0.2% in median replacement time. Mazesoba won four of seven paired trials.
  Its P99 was lower in all seven. Abseil used less memory after replacement
  and removed the best level faster in all seven runs. It can erase a known
  iterator directly. Mazesoba looks up the key during deletion.
- With 128-bit prices, the B+ tree used 41.8% less time per replacement than
  Abseil and won all seven runs. The upper 64 bits vary with the key. The
  result applies to the compiler's `__uint128_t` type and these layouts.
- [Boost `flat_map`](https://github.com/boostorg/container/blob/boost-1.90.0/include/boost/container/flat_map.hpp)
  and [Folly `sorted_vector_map`](https://github.com/meta/folly/blob/v2026.01.05.00/folly/container/sorted_vector_types.h)
  have the fastest large scans. Keeping entries in sorted contiguous storage
  requires moving many entries on random insertions and erases. At 100,000
  64-bit levels those replacements took 28 to 47 **microseconds**.
  `boost::container::map` provides an alternative ordered tree with one node
  allocation per replacement.

### Array, bitmap and sparse fallback

The hybrid uses a fixed range of 8,192 scaled prices and reserves the sparse
B+ tree pool for the maximum live count. At 4,096 levels every possible price
lies inside the dense range. At 8,192 levels half the possible prices lie
inside and a quarter lie on each side. These are separate workloads. Compare
candidates within a given level count.

| Levels | Index | Existing | Replace | Scan | Drain | End bytes |
|---:|---|---:|---:|---:|---:|---:|
| 4,096 | Mazesoba hybrid | 1.41 | 4.04 | 1.51 | 3.61 | 152,112 |
| 4,096 | Mazesoba B+ tree | 42.21 | 114.43 | 0.20 | 17.59 | 114,176 |
| 4,096 | Mazesoba B-tree | 40.59 | 109.30 | 1.44 | 17.04 | 141,824 |
| 4,096 | Abseil B-tree | 41.15 | 115.75 | 0.78 | 12.81 | 93,056 |
| 4,096 | Boost map | 56.01 | 153.55 | 4.90 | 28.52 | 163,840 |
| 4,096 | Boost flat map | 55.37 | 697.22 | 0.23 | 309.77 | 65,536 |
| 4,096 | Folly sorted vector | 55.17 | 1,595.24 | 0.25 | 774.64 | 65,536 |
| 8,192 | Mazesoba hybrid | 23.91 | 65.27 | 0.87 | 10.90 | 262,704 |
| 8,192 | Mazesoba B+ tree | 44.53 | 121.99 | 0.23 | 17.71 | 224,768 |
| 8,192 | Mazesoba B-tree | 48.26 | 118.62 | 1.28 | 17.79 | 281,600 |
| 8,192 | Abseil B-tree | 47.42 | 122.92 | 0.81 | 12.57 | 186,112 |
| 8,192 | Boost map | 66.52 | 179.04 | 5.87 | 27.55 | 327,680 |
| 8,192 | Boost flat map | 64.06 | 1,480.74 | 0.29 | 1,172.84 | 131,072 |
| 8,192 | Folly sorted vector | 61.22 | 3,475.72 | 0.26 | 2,755.04 | 131,072 |

The hybrid adds 37,936 bytes over the native B+ tree here. Both bitmaps and
the slot array account for 34,864 bytes, and the extra sparse roots account
for 3,072 bytes. Dense point operations benefit from direct addressing.
Exporting all prices can be faster with a contiguous sequence or linked leaves.

## Occupancy bits and free slots

The [hierarchical bitmap](../include/mazesoba/detail/bitmap.hpp) and
[Boost `dynamic_bitset`](https://github.com/boostorg/dynamic_bitset/blob/boost-1.90.0/include/boost/dynamic_bitset/dynamic_bitset.hpp)
each clear a live bit, set a free bit and return the first live position.
The table includes the cost of all three operations. Boost uses 64-bit blocks.

| Width | Live bits | Mazesoba | Boost | Mazesoba P99 | Boost P99 | Mazesoba bytes | Boost bytes |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 8,192 | 64 | 9.57 | 3.30 | 39 | 34 | 1,048 | 1,024 |
| 8,192 | 4,096 | 2.64 | 1.51 | 22 | 25 | 1,048 | 1,024 |
| 1,048,576 | 64 | 8.45 | 257.50 | 39 | 1,040 | 133,160 | 131,072 |
| 1,048,576 | 524,288 | 3.44 | 1.67 | 30 | 23 | 133,160 | 131,072 |

Boost wins when the first occupied word is usually near the start. At width
1,048,576 with only 64 live positions, the hierarchy gives 30.5 times the
throughput for 2,088 extra bytes. The book caches its best prices, so ordinary
commands do not always perform this search.

The [native pool](../include/mazesoba/detail/pool.hpp) and
[Boost `simple_segregated_storage`](https://github.com/boostorg/pool/blob/boost-1.90.0/include/boost/pool/simple_segregated_storage.hpp)
use equal-size blocks of 32-byte records. Times are per recycled slot.
P99 is for a batch of 64 releases and 64 acquisitions.

| Slots | Mazesoba | Boost | Mazesoba batch P99 | Boost batch P99 | Bytes each |
|---:|---:|---:|---:|---:|---:|
| 131,072 | 2.04 | 2.69 | 193 | 198 | 4,194,304 |
| 1,048,576 | 7.99 | 7.63 | 1,243 | 1,245 | 33,554,432 |

The lead changes with pool size. At one million slots, batch P99 differs by
only 2 ns. Pool replacement has a weaker case than improving the ID lookup path.

## What the tests measure

Each comparison isolates a data structure. The matching engine is unchanged.
The [order book benchmarks](performance.md) measure actual commands with the native
indexes. Their compiler flags and workloads differ, so the two sets of timings
should be interpreted separately.

The runs used one thread pinned to logical CPU 5 of an Intel Core i7-11700T under
Linux x86-64 on 2026-12-19. SMT and the powersave governor were enabled. The OS could
interrupt the thread. GCC 15.2 compiled the benchmark with
`-std=c++26 -O3 -DNDEBUG -march=native -g`. The source build used Boost 1.90.0,
[Abseil 20260107.0](https://github.com/abseil/abseil-cpp/tree/d407ef122a08203648451e0fec77b3f868b71112),
[Folly v2026.01.05.00](https://github.com/meta/folly/tree/561b4f49e95717614bc8c9d9b23c78c077c7566e)
and fmt 10.1 headers. Only Folly's exception support file needs C++20 for
`std::unexpected_handler`. The benchmark requires F14 SIMD support.

Each of seven trials prepares new inputs from a deterministic seed and shuffles
the candidate order. Every implementation in a group receives the same inputs.
Different price widths get different permutations. Each trial uses three fresh
instances of each container.

1. The bulk pass uses the normal allocator and one clock interval per operation
   type. Linux user-space hardware counters cover that interval. The CSV divides
   time and counters by `count * units`. Throughput in millions of units per second
   is `1000 / ns_per_unit`.
2. The latency pass times each operation with `steady_clock`, including clock
   overhead and outliers. Nearest-rank P50, P99 and P99.9 are per invocation.
   A scan invocation covers the entire index. A pool invocation covers 64 slots.
   For these two cases the bulk cost is per item, and latency is per batch.
   Percentiles from a small number of scans have limited resolution.
3. The untimed allocation pass counts container requests through a PMR resource
   or a rebound allocator. `start_bytes`, `end_bytes` and `peak_bytes` include
   reserved but unused capacity. They exclude object headers, allocator overhead,
   the shared order records, inputs and outputs. `allocations` counts allocation
   requests during that operation type, after initialization. This pass measures
   requested bytes. OS memory statistics such as RSS can differ. Hash
   randomization and allocator choice can change the details of a replay.

The [CSV](container-results.csv) gives the median of each column across trials.
The `runs_*` columns keep individual timings, maxima, slow counts and allocation
counts in trial order. P99 is the median of seven per-trial P99 values. Times
include writing the results to preallocated buffers. Initialization, input
generation, percentile sorting and comparisons with the expected output run
outside the timers. The code checks success conditions during removal and
insertion and verifies all result sequences and final states. It also checks
that Mazesoba makes zero allocator requests in every measured operation.

### Workloads

- [Order IDs](../benchmarks/containers/ids.cpp) use 64-bit keys and 32-bit slots.
  Initial and replacement IDs come from a counter with a random starting value,
  either directly or after a bijective scramble. Each case warms up 1,024 hits and
  misses, then issues 262,144 random queries of each type. `hit` returns the
  slot, `miss` returns the missing sentinel, and `resolve` reads the remaining
  quantity from a 32-byte order record. `replace` looks up a random active ID,
  erases it, writes a fresh ID to the same record and inserts the new mapping.
  The test runs the larger of 524,288 and twice the active count in replacements.
  Each map uses its default hash function.
- [Prices](../benchmarks/containers/prices.cpp) use one ask side and 32-bit
  level slots. All candidates start with the same sorted insertion of half the
  available prices and 1,024 existing-price requests. A sparse price encodes
  its rank in both the top and bottom 32 bits. The hot interval is centered
  in a range of consecutive prices. Read-only `hit` and `miss` run on sparse
  indexes. `existing` uses `get_or_insert` or `try_emplace` on live prices.
  These phases each run 131,072 operations. A replacement erases a random
  live price and adds a random inactive price at the same slot. Each trial
  has 16,384 replacements at 100,000 levels and 65,536 at smaller sizes.
  A scan emits all level slots in ascending price order. After checking all
  live keys, `drain` reads and removes the best 4,096 asks in sequence. Maps
  erase the first iterator. Mazesoba uses the known best price for key-based
  removal. All contiguous maps reserve space for the live count before loading.
- [Bitmaps](../benchmarks/containers/storage.cpp) start with a random subset of
  occupied positions. Each of 262,144 steps clears a random occupied bit, sets
  a random free bit and returns the lowest occupied position. An independent
  ordered set supplies the expected output. The benchmark exercises the ask
  direction, which both interfaces support.
- [Pools](../benchmarks/containers/storage.cpp) preallocate the same number of
  contiguous 32-byte records. Each batch releases 64 distinct slots in shuffled
  order and reacquires 64, checking the LIFO sequence. The Boost adapter
  translates pointers to the same 32-bit indexes the order book uses.

## Reproduce

The comparison is opt-in. With Boost headers and CMake package configurations
for Abseil and Folly installed, set `-DMAZESOBA_BUILD_CONTAINER_BENCHMARKS=ON`.
Use CPU flags compatible with the installed Folly binary, including its hardware
CRC setting.

For the Linux source build used here, install Boost 1.90 headers with their
CMake configuration and fmt 10.1 headers. Provide the pinned source trees
under one directory. No network access occurs during CMake configuration.

```sh
mkdir -p build/deps
git clone --depth 1 --branch 20260107.0 https://github.com/abseil/abseil-cpp.git build/deps/absl
git clone --depth 1 --branch v2026.01.05.00 https://github.com/meta/folly.git build/deps/folly
cmake -S . -B build/containers -G Ninja -DCMAKE_BUILD_TYPE=Release \
    -DMAZESOBA_BUILD_CONTAINER_BENCHMARKS=ON -DCMAKE_CXX_FLAGS=-march=native \
    -DMAZESOBA_CONTAINER_SOURCES="$PWD/build/deps"
cmake --build build/containers --target mazesoba_container_bench mazesoba_reserve_probe
ctest --test-dir build/containers -R container_replay --output-on-failure
build/containers/benchmarks/containers/mazesoba_reserve_probe
exe=build/containers/benchmarks/containers/mazesoba_container_bench
"$exe" --cpu=5 --trials=7 --perf > build/container-trials.csv
python3 benchmarks/containers/summarize.py --trials=7 \
    < build/container-trials.csv > build/container-results.csv
```

Select an available CPU or omit `--cpu` to pin to the initial CPU on Linux.
Omit `--perf` when hardware counters are restricted or multiplexed. This leaves
the event columns blank. Use `--suite=id|price|bitmap|pool` to select a family,
or `--quick` to check reduced inputs without collecting publishable timings.
The summary script accepts an odd number of trials and rejects incomplete groups.

For sanitizer checks, the reduced replay passed with GCC 15.2 AddressSanitizer
and separately with Clang 21 UndefinedBehaviorSanitizer. GCC 15.2's undefined
behavior instrumentation rejects a constant expression in this Abseil release's
`hash_policy_traits.h`. This affects the optional comparison when enabling the
combined sanitizer preset. The core tests do not require Abseil.
