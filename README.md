# Mazesoba

Mazesoba is a header-only C++26 matching engine for a single instrument. One thread owns each
order book. It processes good-till-cancelled (GTC) limit orders and cancellations in arrival
order. Orders match at the resting price, with price priority and FIFO within a price level.
The synchronous `apply` call handles partial fills and sweeps across multiple levels.

## Build and test

Use a 64-bit environment, a compiler that supports C++26 mode and `__uint128_t`, CMake 3.30 or
later, and Ninja. The library has been tested with GCC 15 and Clang 21 on Linux x86-64.

```sh
cmake --preset debug
cmake --build --preset debug
ctest --preset debug
./build/debug/mazesoba_example
```

The `release` preset also builds the order book, sliding window, tree and node search benchmarks.
The `native` preset adds `-march=native` for local tests and benchmarks. Run its
binaries on a CPU that supports the build target. The optional
[container comparison](docs/containers.md#reproduce) requires Boost, Abseil and Folly.
The `asan` preset enables AddressSanitizer and UndefinedBehaviorSanitizer.
To embed the library in another CMake project, use
`add_subdirectory(mazesoba)` and link against `mazesoba::mazesoba`. Tests, examples, and
benchmarks default to off when Mazesoba is a subproject.

If a sandbox prevents LeakSanitizer from attaching to threads, run
`ASAN_OPTIONS=detect_leaks=0 ctest --preset asan` for address and undefined behavior checks.
Run the Release test executables under Valgrind to check for leaks separately.

The optional [Lean verification job](docs/lean-verification.md#reproduce) checks
the matching rules, [storage algorithms](docs/lean-storage-verification.md)
and recovery across index policies. It compares C++ traces with the Lean models,
including [prefetch targets at each command boundary](docs/lean-storage-verification.md#prefetch-address-replay).
With Lean 4.19.0 and Python 3 available, run `python3 lean/verify.py --clean`
from the repository root. The library and regular C++ tests build independently of Lean.

## Place and cancel orders

```cpp
#include <mazesoba/order_book.hpp>

using namespace mazesoba;
using book = order_book<2, 3>;

int main() {
    book orders({.max_orders = 100'000, .dense_start = {9'900}, .dense_width = 201});
    auto first = orders.apply(book::limit_order{{1}, side::sell, {10'000}, {125}});
    if (first.code != status::accepted) return 1;

    book::trade last{};
    auto result = orders.apply(book::limit_order{{2}, side::buy, {10'100}, {200}},
                               [&](const book::trade& fill) noexcept { last = fill; });
    // Order 2 buys 0.125 at 100.00. Its remaining 0.075 rests at 101.00.
    if (last.execution_price.value != 10'000 || result.remaining.value != 75) return 1;
    return orders.apply(cancel_order{{2}}).code == status::cancelled ? 0 : 1;
}
```

The [complete example](examples/matching.cpp) also demonstrates snapshot recovery.
Pass a `book::limit_order`, a `cancel_order`, or a `book::command` variant to `apply`.
Omit the trade callback to discard individual fill reports.

- The callback receives each `const book::trade&` in execution order. Its fields are `maker`,
  `taker`, `execution_price`, and `amount`. The reference is valid only during the call.
  The callback must be `noexcept` and must never reenter the book, modify the current command,
  or suspend. A single command can generate up to `max_orders` trades. Preallocate any output
  buffers if the callback also needs to avoid allocations.
- When `apply_result::code` is `accepted`, `filled` is the total executed quantity and
  `remaining` is the quantity added to the book. A successful cancellation returns `cancelled`.
  Cancellations and rejections set both quantities to zero. A rejection leaves the book
  unchanged and emits no trades.
- `find(order_id)`, `best_bid()`, and `best_ask()` return optional copies. IDs must be unique
  among live orders in the same book. Zero is a valid ID. Before reusing an ID, the caller
  must ensure that old commands cannot execute again.
- Prices and quantities must be positive. Invalid sides, zero prices, zero quantities,
  duplicate live IDs, unknown cancellation IDs, and insufficient capacity have distinct
  status codes. A full book can still match orders. Only orders requiring an additional
  live slot receive `capacity_exceeded`.

## Precision and integer widths

`order_book<PricePrecision, QuantityPrecision>` accepts scaled unsigned integers.
The next two arguments optionally select the price and quantity types. The caller parses
external messages, scales the values, and checks their ranges. Read the raw integer through
`.value`. Prices, quantities, and order IDs have distinct types. Changing a field's precision
also changes its type.

```cpp
using u64 = std::uint64_t;
using u128 = mazesoba::uint128_t;
using A = mazesoba::order_book<2, 8>;                 // Defaults to 64/64
using B = mazesoba::order_book<2, 18, u64, u128>;
using C = mazesoba::order_book<18, 8, u128, u64>;
using D = mazesoba::order_book<18, 18, u128, u128>;
```

For a width of `w` bits and `p` decimal places, the maximum value is `(2^w - 1) / 10^p`.
The supported precision is 0 to 19 decimal places for 64 bits and 0 to 38 for 128 bits.
At 18 decimal places, `uint64_t` represents at most 18.446744073709551615. Choose price and
quantity widths independently for each instrument. Matching uses integer comparisons and
subtraction.

## Compile-time options

Use `order_book<2, 3>` for the defaults. To change a policy, pass a
`book_options` value as the third argument of `order_book_with`. Specify
only the fields you need, in declaration order. The optional price and
quantity types follow the options and default to `std::uint64_t`.

```cpp
using namespace mazesoba;
using shared = order_book_with<2, 3, {.storage = order_storage::shared_blocks}>;
using tracking_book = order_book_with<2, 3, {.window = window_mode::adaptive}>;

constexpr book_options settings{
    .ids = id_index_kind::grouped,
    .maker = maker_lookup::bucket,
    .window = window_mode::adaptive,
    .tracking = {.sample_interval = 32, .confirmations = 2},
};
using regular = order_book_with<2, 3, settings>;
using wide_price = order_book_with<18, 3, settings, uint128_t>;
```

| Field | Default | Selects |
|---|---|---|
| `hybrid` | `true` | Dense array and bitmaps alongside the sparse trees |
| `tree` | `tree_kind::bplus` | Sparse price tree |
| `ids` | `id_index_kind::linear` | Order ID index |
| `nodes` | `tree_options{}` | Sparse node search, shifts and layout |
| `maker` | `maker_lookup::by_id` | Lookup when removing a filled maker |
| `storage` | `order_storage::flat` | Order pool |
| `window` | `window_mode::fixed` | Price window movement |
| `tracking` | `tracking_options{64, 3}` | Adaptive sampling interval and confirmations |

`order_book_with` aliases the same `order_book` specialization as the
equivalent positional arguments. Existing calls keep their meaning.
The compiler checks policy combinations. Pass capacity, the initial dense
range and any shared slot budget to the constructor.

## Capacity and price indexes

Use `.hybrid` to control the dense array and hierarchical bitmaps and
`.tree` to select the tree for sparse prices. Inspect the choices at compile time through
`book::use_hybrid` and `book::sparse_tree`.

```cpp
using namespace mazesoba;
using pure = order_book_with<2, 3, {.hybrid = false}>;  // B+ tree only
using hybrid = order_book<2, 3>;                       // Array, bitmaps and B+ tree
using pure_b = order_book_with<2, 3, {.hybrid = false, .tree = tree_kind::btree}>;
using hybrid_b = order_book_with<2, 3, {.tree = tree_kind::btree}>;

pure a({.max_orders = 100'000});
hybrid_b b({.max_orders = 100'000, .dense_start = {9'900}, .dense_width = 201});
```

Choose `.hybrid = false` for a tree-only book. This specialization keeps one tree per side and omits
range checks, the array, and both bitmap objects. It requires `dense_start` and `dense_width`
to be zero. In a hybrid book, a zero width routes every price through a tree
while retaining the hybrid logic.
See the [benchmark results](docs/performance.md) for a comparison.

Set `max_orders` to the maximum number of live orders, from 1 through `2^32 - 1`
for flat or shared storage. [Exclusive blocks](#order-storage) support up to `2^29 - 1`.
The constructor uses the supplied `std::pmr::memory_resource*` to allocate the order pool,
price level pool, ID hash table, optional dense index, and tree node pool. The resource must
outlive the book. Invalid configurations throw `std::invalid_argument`. Allocation failures
surface during construction. The breakdown returned by `memory()` excludes the book object
and allocator overhead.

- The optional `dense_start` and `dense_width` define the initial range in scaled price units.
  The range starts at `dense_start` and spans `dense_width` consecutive prices. Its last price
  must fit the price type. The maximum width is `2^32 - 1`.
- Inside the range, both sides share an array of price level slots and each side has its own
  hierarchical bitmap. Below and above the range, each side uses separate trees backed by a
  shared node pool. Both sides cache their best price. Price priority holds across all ranges.
- Each price level has a doubly linked FIFO queue. Both tree types reserve enough space
  for every order to occupy a distinct price level.
- The core `apply` path performs no allocations, locking, clock reads, or I/O. An application
  can create the book on an okonomiyaki shard, supply the shard's memory resource, and
  schedule coroutines between complete commands.

The default `window_mode::fixed` keeps that range in place. Hybrid books can
opt into a [sliding price window](docs/sliding-window.md). Choose
`window_mode::manual` to call `step_toward(target_start)` between commands,
or `window_mode::adaptive` to track the quoted midpoint. Each step moves at
most one level in and one out, regardless of price distance. The array
continues to hold 32-bit level IDs. Orders and FIFO links stay in their pools.

```cpp
using namespace mazesoba;
using tracking_book = order_book_with<2, 3, {.window = window_mode::adaptive}>;
tracking_book moving({.max_orders = 100'000, .dense_start = {9'900}, .dense_width = 201});
```

### Order ID index

Select the ID index with `.ids`. The default is `id_index_kind::linear`.
Inspect it through `book::id_policy`. Both choices reserve at least two slots per
possible live order and check the complete 64-bit ID on candidate matches.

```cpp
using namespace mazesoba;
using grouped = order_book_with<2, 18, {.ids = id_index_kind::grouped}, std::uint64_t, uint128_t>;
grouped book_with_groups({.max_orders = 100'000, .dense_start = {9900}, .dense_width = 201});
```

- `linear` probes 8-byte buckets and shifts surviving entries back on deletion.
- `grouped` packs twelve tags, twelve slot IDs and a probe overflow count into
  64 bytes. SSE2 or AArch64 NEON filters tags where available. Other targets use
  scalar comparisons. Erasing a key leaves all other entries in place.

Neither index resizes after construction. Memory use depends on capacity rounding.
Use `memory().id_index` for the reserved byte count and compare the choices on a
representative command stream. Concentrated hash collisions can lengthen probe paths
for both policies.
See the [paired results and offline trace format](docs/index-performance.md).

### Optional price and maker optimizations

Set `.nodes` to a `tree_options` value and `.maker` to a `maker_lookup`
policy. All price options default to `false`. Maker lookup policies other
than `by_id` require grouped IDs.

```cpp
using namespace mazesoba;
constexpr book_options sparse{
    .hybrid = false,
    .ids = id_index_kind::grouped,
    .nodes = {.simd_search = true, .masked_shifts = true},
    .maker = maker_lookup::bucket,
};
using fast = order_book_with<2, 3, sparse>;
constexpr book_options wide{
    .tree = tree_kind::btree,
    .nodes = {.simd_search = true, .split_prices = true},
};
using split = order_book_with<18, 3, wide, uint128_t>;
```

| Option | Effect |
|---|---|
| `simd_search` | Search 64-bit columns using AVX-512F, AVX2 or AArch64 NEON when enabled for the target. Nodes with fewer than eight live keys keep scalar search. |
| `masked_shifts` | Use AVX-512F to shift 64-bit prices and their slots together. Direct deletion of a leaf extremum keeps ordinary moves. |
| `split_prices` | Store 128-bit prices as two 64-bit columns. Experimental. Enable `simd_search` to vectorize column searches. |

The compiler target selects the available paths. Use consistent target flags
across translation units. Unsupported paths fall back to scalar comparisons or
standard moves. The library target exports no CPU flags. Prices in the dense
interval continue to use the array and bitmaps.

Grouped IDs also support `by_slot`, `home_lane` and `bucket` for a fully
filled maker. The last two store one or three bytes in existing order padding.
Displaced home-lane entries and bucket hints above 6,291,456 orders of capacity
fall back to a slot probe. All incoming commands still check complete IDs.
Inspect the selected settings through `book::node_policy` and `book::maker_policy`.
See the [paired measurements](docs/simd-performance.md) before enabling them.

### Order storage

The default `order_storage::flat` reserves one slot per possible live order.
A cancellation or full fill puts its slot on a free list for immediate reuse
at any price. This keeps posting and cancellation cheap and makes the slot
count equal to `max_orders`.

To group orders at a price, set `.storage = order_storage::shared_blocks`.
A new order tries the eight-order block at its FIFO tail,
then an empty block. If needed, it borrows a free slot from a different
price. FIFO priority and the logical snapshot format are the same for all pools.

```cpp
using namespace mazesoba;
using book = order_book<2, 3>;
using shared = order_book_with<2, 3, {.storage = order_storage::shared_blocks}>;

book orders({.max_orders = 1'000'000});      // 1,000,000 slots
shared padded({.max_orders = 1'000'000});    // 2,500,000 slots
shared compact({.max_orders = 1'000'000, .order_slots = 1'000'000});
```

If you previously set a nonzero `order_slots` on a default book, select
`shared_blocks` explicitly. Flat and exclusive books reject a nonzero value
with `std::invalid_argument`. For a shared book, zero selects
`S = min(ceil(5N / 2), 2^32 - 1)`. An override must lie between
`N = max_orders` and `2^32 - 1`. Inspect the policy with `book::storage_policy`
and usable slots with `orders.order_slots()`. The live order limit, level
pool, ID table and price indexes always use `N`.

| Policy | Reservation | Cross-price reuse |
|---|---|---|
| `flat` (default) | `N` orders | As soon as the order leaves |
| `shared_blocks` | `ceil(S / 8)` blocks | When the tail block and the empty block pool cannot serve an arrival |
| `exclusive_blocks` | `N` blocks | Once the entire block is empty |

With one million orders, 64-bit prices and quantities, a B+ tree only
and linear IDs, the default book reserves 87.48 MiB in total. Shared blocks
with the automatic budget reserve 133.59 MiB. For block pools,
`memory().orders` includes the backing blocks, free masks, any bitmap and
padding. See the [order pool comparison](docs/order-blocks.md) for posting,
cancellation and same-price matching measurements.

The [Lean refinement proof](docs/lean-storage-verification.md#shared-order-blocks)
covers shared and flat order storage. It shows that every valid shared slot
budget preserves the logical events and snapshots. The verification job also
compares C++ allocation traces with the executable Lean model.

## Snapshots and command replay

Call `capture()` between commands to obtain an owning logical snapshot. This convenience
function allocates an output vector. To stream into an external buffer, use `metadata()`
and `visit_orders(visitor)`. Keep the book unchanged throughout the visit. The export lists
bids before asks, best price first on each side, and orders in FIFO order within each level.
Each entry records its remaining quantity.

The application stores the snapshot and log position at the same command boundary. It owns
persistence, encoding, ordering, and deduplication. Encode logical fields independently of
the C++ memory layout. The target must be empty and match the snapshot version, integer
widths, precisions, and maximum live order count. Recovery can change the tree type, hybrid
setting, dense range, window policy, ID index, node layout, maker lookup, order storage
and slot budget. A successful restore uses the destination's current range and restarts
automatic sampling. The snapshot omits window position and tracking history.
These choices leave command, trade and snapshot types unchanged. Restore rebuilds all hints.

```cpp
book orders({.max_orders = 100'000});
auto saved = orders.capture();
book recovered({.max_orders = orders.capacity()});
if (recovered.restore(saved) == snapshot_error::none) {
    // Replay each later committed command in order with recovered.apply(cmd).
    // Omit the trade callback to avoid publishing fills twice.
}
```

You can also call `restore(header, span)` directly. Failure leaves the target unchanged.
Success rebuilds all indexes. The application manages distributed commits and log sequence
numbers. The core has no link-time dependency on a coroutine library, a log library, or Lean.

### Prefetching a backlog

When several commands are already available, the owner can hint that a future command
will access the ID index. The const `prefetch` overloads accept an `order_id`, limit
order, cancellation or command variant. Each hint targets the initial hash bucket and
leaves the book unchanged. Apply every command in order, even when IDs are reused.
The hint is optional and has no effect on platforms without a supported prefetch builtin.

```cpp
void replay(book& orders, std::span<const book::command> ready) {
    constexpr std::size_t ahead = 8;
    for (std::size_t i = 0; i < ready.size(); ++i) {
        if (i + ahead < ready.size()) {
            orders.prefetch(ready[i + ahead]);
        }
        (void)orders.apply(ready[i]);
    }
}
```

Process a lone command immediately. Choose a distance with the order book benchmark
using `--prefetch=0` as the control. Distances are measured in commands, and the timer
includes the hints. The [example](examples/matching.cpp) checks each replay result.

### Applying ready commands

`apply_ready` takes a span of already available commands, a required result
callback and an optional trade callback. Both callbacks must be `noexcept`.
It emits trades in execution order, then one result per command, including
rejections. It continues through the entire span. Each callback reference
is valid only for that invocation. Keep the input immutable and avoid
re-entry or suspension for the duration of the call.

```cpp
using namespace mazesoba;
using book = order_book<2, 3>;
book orders({.max_orders = 100'000});
const std::array<book::command, 3> ready{
    book::limit_order{{1}, side::sell, {10'000}, {125}},
    book::limit_order{{2}, side::buy, {10'100}, {200}},
    cancel_order{{2}}};
std::array<book::apply_result, ready.size()> results{};
std::size_t i = 0;
orders.apply_ready(ready, [&](const auto& r) noexcept { results[i++] = r; });
```

The default `apply_ready<hash_mode::simd, prefetch_schedule::staggered>`
prefetches one ID eight commands ahead. Use `prefetch_schedule::block` to
issue the next block's hints together. Both use two eight-hash buffers on the
stack. Select `hash_mode::scalar` to prepare scalar hashes with any schedule.
Spans shorter than eight use individual `apply` calls.

Grouped ID indexes also support two opt-in schedules for cancellation-heavy
backlogs. Choose the schedule at each call, without rebuilding the book.

```cpp
using namespace mazesoba;
using grouped_book = order_book_with<2, 3, {.ids = id_index_kind::grouped,
                                            .maker = maker_lookup::bucket}>;

void drain(grouped_book& orders, std::span<const grouped_book::command> ready,
           auto&& on_result, auto&& on_trade) {
    orders.apply_ready<hash_mode::simd, prefetch_schedule::three_stage>(
        ready, on_result, on_trade);
}
```

| Schedule | +16 commands | +8 commands | +4 commands |
|---|---|---|---|
| `two_stage` | ID home group | One candidate order for a cancel | — |
| `three_stage` | ID home group | One candidate order for a cancel | FIFO neighbours and the level at a queue endpoint |

Both schedules use three eight-hash buffers (192 bytes) for spans of at least
32 commands. Shorter spans and builds without prefetch support use the
staggered path. The book never waits to fill a span. Only hashes persist
across commands. The third stage checks the full ID before following links.
Execution always looks up the order again in the current book.

Hints depend on future commands, regardless of whether the current command
will trade. Reading a future order can increase the current command's tail
latency. [Compare schedules](docs/order-id-index-plan.md#2-grouped-prefetch)
on your backlog sizes and track trade and cancellation latency separately.

## Verification and performance

- [Sliding window API, verification and performance](docs/sliding-window.md)
- [Sliding window design and test plan](docs/sliding-window-plan.md)
- [Batch optimization plan for ready commands, sparse trees and snapshot restore](docs/batch-optimization-plan.md)
- [Order book index optimization plan](docs/index-optimization-plan.md)
- [SIMD options, benchmark results and reproduction](docs/simd-performance.md)
- [Why P99.9 reached 9 microseconds at one million orders](docs/million-order-tail.md)
- [SIMD implementation plan and prototype results](docs/simd-optimization-plan.md)
- [SIMD research for B+ trees and B-trees, including search, shifts and compression](docs/simd-tree-research.md)
- [Index policies, prefetch distances and trace replay](docs/index-performance.md)
- [State transitions and proof goals for Lean](docs/semantics.md)
- [Checked Lean theorems, C++ comparisons and reproduction instructions](docs/lean-verification.md)
- [Storage, streaming, SIMD and cross-policy restart proofs](docs/lean-storage-verification.md)
- [Lean verification plan and acceptance criteria](docs/lean-proof-plan.md)
- [Independent reference model](tests/reference.hpp), [randomized differential and replay tests](tests/differential.cpp), and [finite-state enumeration](tests/exhaustive.cpp)
- [Benchmark methodology, results, and configuration guidance](docs/performance.md)
- [ID maps, price indexes, bitmaps and pools compared with Boost, Abseil and Folly](docs/containers.md)
