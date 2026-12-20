# Lean verification of storage and execution

[Phases 5 and 6](lean-proof-plan.md#phase-5-refine-the-default-implementation)
connect the matching rules to a third executable model. The model keeps
slots, FIFO links, cached best levels, price indexes, ID tables and pool
state across commands. All the policies share one proof of the streaming
loop and one proof of recovery. The [first report](lean-verification.md)
describes the independent allocation rule, the natural-number model and
the bounded-integer model.

## What the final theorem says

[`cross_policy_restart`](../lean/Mazesoba/Storage/History.lean) starts
from any represented book. Choose a prefix, a checkpoint at its end and any
list of subsequent ready spans. Either part can be empty. The source and
destination may choose different order pools, slot budgets, dense windows,
trees, ID indexes, maker lookups, search algorithms, hash modes and prefetch
schedules.

1. The source executes the prefix and captures a logical snapshot. The
   empty destination loads it successfully and represents the same book.
2. Continuing the source in a single span and resuming the destination in
   the supplied spans produce the same trades and results in order. Both
   final storage states represent the same well-formed book.
3. The prefix and suffix together give the unique legal history, with
   exactly one result per command. They also agree with the fixed-width
   `wRun` over the original input.
4. [`observe_rep`](../lean/Mazesoba/Storage/Observe.lean) identifies size,
   capacity, emptiness, both best prices, lookup of every ID, ordered
   visits, header fields and the complete snapshot. `every_prefix` lets
   a caller stop and make these observations at any command boundary.

For moving bounds, [`tracked_restart`](#sliding-windows) extends this result
to the circular price index and the adaptive sampling clock.

[`default_book`](../lean/Mazesoba/Storage/History.lean) models 64-bit fields,
a hybrid B+ tree, linear IDs, scalar search and hashing, and a flat pool
with one slot per possible live order. It derives the initial representation
from the configuration and handles any finite command sequence.
The [shared block proof](#shared-order-blocks) covers the optional shared
pool with its automatic budget and every valid explicit budget.
The [sliding window proof](#sliding-windows) treats maintenance as a
separate transition on an already represented book.

### Preconditions

- [`Policy.OK`](../lean/Mazesoba/Storage/Common.lean) requires a capacity
  from 1 to `2^32 - 1` and independent 64- or 128-bit price and quantity
  fields, with at most 19 or 38 fractional digits respectively. The dense
  start must fit the price field, the width must fit 32 bits and a nonempty
  interval must have a representable last price. Tree-only policies have
  zero start and width.
- For logical capacity `N`, `.shared 0` uses
  `S = min(ceil(5N / 2), 2^32 - 1)` usable slots. An explicit nonzero
  `.shared S` requires `N ≤ S ≤ 2^32 - 1`. The `.flat` policy has `S = N`.
- Both policies use the same logical configuration, including capacity,
  precisions and field widths. A different field width still fails the
  snapshot compatibility check. The width agreement theorem applies to
  separate executions over common inputs.
- [`Rep cfg b s`](../lean/Mazesoba/Storage/Rep.lean) includes source policy
  validity, logical well-formedness and the storage invariants below.
  `init_rep` supplies it for an empty book with any valid policy.
- Commands fit their fields. They can contain invalid side bytes, zero
  prices or quantities, duplicate IDs and unknown cancels. Capacity
  rejections and ID reuse are included. Prices and quantities are scaled
  integers throughout.

## Proof outline

### Streaming execution and recovery

The [streaming loop](../lean/Mazesoba/Storage/Loop.lean) records a trade
before the corresponding maker mutation. Its return type keeps the emitted
prefix even on an internal fault. This makes loss of a maker after emission
observable. `loop_ok` takes a contract for reading, reducing and removing
the head. `concrete_ok` discharges it with the [maker operations](../lean/Mazesoba/Storage/Maker.lean).
Each recursive fill removes one opposing order. A partial fill reduces the
head and stops. The starting number of opposing orders bounds the loop.

[`finish_ok`](../lean/Mazesoba/Storage/Finish.lean) connects slot availability
to the logical capacity test. A filled order with a positive residual must
have removed at least one maker. Linear deletion may invalidate a saved
vacancy, so the residual probes again after trading. Grouped deletion
preserves the original vacancy. [`exec_refines_step`](../lean/Mazesoba/Storage/Execute.lean)
then proves that execution returns a result without fault, emits exactly
the specified trades and preserves `Rep`. Its only premises are `Rep` and
`Fits`. In particular, **`no_late_rejection` proves that any command which
emits a trade finishes with `accepted`**.

[`restore_refines`](../lean/Mazesoba/Storage/Restore.lean) covers arbitrary
snapshots and represented targets. It preserves the validator's error
precedence for nonempty targets, metadata, counts and the first offending
entry. The [entry checks](../lean/Mazesoba/Storage/Sequence.lean) use the
previous entry and current best bid. Induction over the accepted prefix
shows that loading reconstructs every queue in the supplied order. A late
failure clears the partially loaded book. `restore_unchanged` proves
logical identity on failure, allowing different free lists. `migrate`
combines capture, target initialization and successful restore.

### Shared order blocks

[`shared_blocks_refine`](../lean/Mazesoba/Storage/SharedRefinement.lean)
starts from **any represented state** and runs any finite log of commands
that fit the configured field widths. It proves that the shared pool
execution finishes without a model fault, emits exactly the logical events
and preserves both the book representation and the allocator invariant.
The theorem gives the unique legal history, including rejected orders.
[`shared_flat_equivalent`](../lean/Mazesoba/Storage/SharedRefinement.lean)
starts both policies empty. It proves equality of the event streams, sizes,
best prices, ID lookups, ordered visits and snapshots. Their slot numbers
can differ.

For example, the automatic shared budget gives a capacity-four book ten slots.
The first three arrivals at different noncrossing prices take slots 0, 8
and 1. The second arrival opens a short block and the third borrows a
lane. The [representation](../lean/Mazesoba/Storage/Rep.lean) bounds a
live slot by `S`. It bounds the number of live orders and price levels by
`N`. Both sides use one order pool. The ID table and snapshot header
continue to use `N`.

| Proof | Invariant or operation |
|---|---|
| [Budget and addressing](../lean/Mazesoba/Storage/SharedRefinement.lean) | `shared_bounds` covers the 64-bit rounding intermediates, the 32-bit sentinel and the final short block. `stack_safe` proves that the free stack terminates and its link slots are unoccupied. |
| [Free masks](../lean/Mazesoba/Storage/BlockMask.lean) | Each bit denotes a usable, unreserved lane. The proof covers the byte bound, trailing-zero scan, clearing the lowest bit and setting a bit on release. Padding never becomes available. |
| [Partial blocks](../lean/Mazesoba/Storage/BlockBitmap.lean) | Stored bitmap words describe exactly the nonempty blocks with free lanes. Edits propagate only on a change in membership. The executable model descends these words to select the lowest block number. |
| [Block state](../lean/Mazesoba/Storage/BlockArena.lean) | The unused suffix, empty stack, partial blocks and full blocks remain consistent after opening, taking and releasing a lane. Stack entries are unique. |
| [Allocation](../lean/Mazesoba/Storage/BlockAcquire.lean) | A free lane at the FIFO tail takes priority, then a recycled block, then a new block. If all blocks are in use and fewer than `S` lanes are occupied, `borrow_ok` proves the bitmap has a valid candidate. |
| [Deferred vacancy](../lean/Mazesoba/Storage/SharedPool.lean) | The first release from a full pool leaves a single reserved lane outside the live set. `sole_vacancy` proves it is the only available address. The next insertion consumes it or a second release flushes it. Reset is safe with stale mask bytes. |
| [Order pool](../lean/Mazesoba/Storage/OrderPool.lean) and [FIFO tail](../lean/Mazesoba/Storage/Rest.lean) | The allocation hint comes from the stored FIFO. Every successful insert gets a fresh slot. Only FIFO links determine execution order. Arbitrary cancellation and maker removal use the same [release path](../lean/Mazesoba/Storage/Remove.lean). |

The [fast paths](order-block-fast-path-plan.md) preserve slot selection.
[`acquireTailFirst_eq` and `releaseWithRoom_eq`](../lean/Mazesoba/Storage/SharedPool.lean)
prove equality of the complete allocator transitions, including the returned
slot, relative to vacancy-first allocation and the original release rule.
A reserved lane keeps the mask of every live tail zero. A reservation can
only be created or flushed when a removal leaves one or two available lanes.
[`cachedValid_eq`](../lean/Mazesoba/Storage/BlockMask.lean) justifies the
mask used when opening and reclaiming a block.
[`shared_array_layout`](../lean/Mazesoba/Storage/SharedRefinement.lean)
checks the padded byte count, per-block alignment offsets and direct slot
addressing for 32- and 40-byte orders. The C++ allocator supplies the aligned base.

[`Bitmap.Image.stop_first`](../lean/Mazesoba/Storage/BitmapWords.lean)
shows when a single edit of word `x / 64` gives the entire bitmap update.
At any positive depth, a set can stop if the old word was nonzero and a
reset can stop if the new word is nonzero. This applies to both the shared
pool and the dense price index.

[`empty_after_unlink` and `head_prev`](../lean/Mazesoba/Storage/Fifo.lean)
justify deciding whether to retire a level from the two saved links and
skipping the predecessor read for makers. The [level removal model](../lean/Mazesoba/Storage/Trim.lean)
branches on the saved links.

The original single-step, recovery and history theorems now use this
representation through `OrderPool.OK`. The [audit](../lean/Audit.lean)
pins the default policy, the budget expression and the two refinement
statements. See the [C++ placement tests](#differential-evidence) for
the implementation comparison.

### Storage invariants

| Component | What the representation and operation proofs establish |
|---|---|
| [Flat and level pools](../lean/Mazesoba/Storage/Pool.lean) and [FIFO](../lean/Mazesoba/Storage/Fifo.lean) | The live, free and unused slots partition each pool. Live slots exclude the sentinel. Stored head, tail, predecessor and successor links describe a unique acyclic queue. Appending and arbitrary unlink preserve both directions. [Queue walks](../lean/Mazesoba/Storage/Queues.lean) read the links for capture. |
| [Level creation](../lean/Mazesoba/Storage/Create.lean), [rest](../lean/Mazesoba/Storage/Rest.lean) and [removal](../lean/Mazesoba/Storage/Remove.lean) | Each price has one nonempty queue and each order has one live slot. The existing-best shortcut preserves the cache. A non-best hit may change tree shape. Reusing a level starts a new queue. Removal releases an empty level and selects the next best when needed. |
| [ID probing](../lean/Mazesoba/Storage/Probe.lean) and [linear erase](../lean/Mazesoba/Storage/Linear.lean) | Full IDs distinguish colliding keys. Modular distance and a bounded probe handle wraparound and prove termination. Backward shifts preserve reachability. A table with more than `2^32` positions uses the full hash to recover the home position. |
| [Grouped counters](../lean/Mazesoba/Storage/Counters.lean) and [maker hints](../lean/Mazesoba/Storage/Fields.lean) | The count at a group equals the number of live probe paths crossing it. Increment and decrement maintain this equality without overflow or underflow. A hole can precede a duplicate. [Stored-field lookup](../lean/Mazesoba/Storage/IdState.lean) agrees with full lookup for live makers under `by_id`, `by_slot`, `home_lane` and `bucket`. Three-byte bucket hints fall back above `2^20` groups. |
| [Dense interval](../lean/Mazesoba/Storage/Ranges.lean) and [price edits](../lean/Mazesoba/Storage/PriceEdit.lean) | Lower-bound and width checks justify subtraction and narrowing. The strict spread excludes simultaneous ownership of a shared dense cell. `Index.pop_best` gives the same result as erasing the extremum and reading the best across the lower, dense and upper ranges, including zero width. |
| [Bitmap words](../lean/Mazesoba/Storage/BitmapWords.lean) and [reads](../lean/Mazesoba/Storage/BitmapRead.lean) | Each summary bit describes a nonempty child. Updates propagate until the word's emptiness stops changing. Descent, path ascent after removal and both walks use stored words. The [layout proof](../lean/Mazesoba/Storage/BitmapLayout.lean) bounds offsets and indices for at most six layers. |

### Sparse trees and node operations

The [tree model](../lean/Mazesoba/Storage/Sparse.lean) combines an ordered
[shape](../lean/Mazesoba/Storage/Shape.lean) with a single in-order sequence
of key and level-slot pairs. The shape specifies which interval belongs to
each subtree. For a B+ tree, internal guides are child maxima. A B-tree
counts one extra position in a subtree span so adjacent children can share
a real separator in the parent. [`locate_rank`](../lean/Mazesoba/Storage/Descent.lean)
relates searches through these guides to the rank in the entire sequence.

- [Growth](../lean/Mazesoba/Storage/Grow.lean) splits full nodes on descent,
  including on hits. [Deletion](../lean/Mazesoba/Storage/Shrink.lean) repairs
  underflow by borrowing or merging and can contract the root.
  [Payload identities](../lean/Mazesoba/Storage/Rebalance.lean) cover median
  promotion, predecessor replacement and rotations through a separator.
- [Leaf growth](../lean/Mazesoba/Storage/LeafGrowth.lean) and [repair](../lean/Mazesoba/Storage/LeafRepair.lean)
  identify the one adjacent pair affected by a split or merge. Internal
  rebalancing leaves the sequence of descendant leaves intact.
  [Link updates](../lean/Mazesoba/Storage/LeafLinks.lean) splice in the
  new right neighbor or unlink the old one. [Leaf state](../lean/Mazesoba/Storage/LeafState.lean)
  carries these links and both endpoints across commands.
- [Leaf reads](../lean/Mazesoba/Storage/LeafRead.lean) follow stored B+
  links in both directions. [B-tree traversal](../lean/Mazesoba/Storage/Traversal.lean)
  interleaves internal entries with children. Both trees use the stored
  first and last leaf for extremum queries. After a best-price removal,
  a valid empty range triggers fallback. A broken endpoint is a fault.
- The [arena bound](../lean/Mazesoba/Storage/Arena.lean) is
  `floor(N / (m - 1)) + 3R + 2` for B+ and `floor(N / m) + R + 2` for
  B-tree. Here `N` is order capacity, `m` is the minimum non-root occupancy,
  and `R` is four for hybrid and two for tree-only. Node count increases
  monotonically during a descent. [`get_level_allocates`](../lean/Mazesoba/Storage/Allocation.lean)
  bounds every intermediate acquisition, including a root split before a
  fresh level exists. The [node pool](../lean/Mazesoba/Storage/NodePool.lean)
  carries live and free slots across commands.
- [`Rep.node_layout`](../lean/Mazesoba/Storage/Placement.lean) partitions
  any permutation of the live node slots among all trees. Each leaf
  name has a distinct live address within that tree's share. Every
  non-null link from a live leaf or endpoint resolves to one of these
  addresses, and every assigned address is below the sentinel.

### SIMD and ready spans

[`Node.lower_rank`](../lean/Mazesoba/Storage/Search.lean) counts the live
keys strictly below the query. The [x86 proof](../lean/Mazesoba/Storage/X86.lean)
covers the AVX-512 stop bit, arbitrary stale suffix lanes, AVX2 signed
bias and lane order. The NEON proof handles accumulated comparisons and
the scalar tail. Lexicographic high and low words implement unsigned
128-bit comparisons. [Masked moves](../lean/Mazesoba/Storage/Shift.lean)
preserve the source outside the destination interval and keep key, slot
and split columns paired through [insertion and erasure](../lean/Mazesoba/Storage/Edit.lean).

The [tag masks](../lean/Mazesoba/Storage/Tags.lean) expose only the twelve
payload bytes of a group. The four counter bytes cannot produce a hit.
[Bit scans](../lean/Mazesoba/Storage/BitScan.lean) enumerate matching
lanes by reading and clearing the least set bit. Candidate checks still
compare the relevant ID or maker slot.

[Hash preparation](../lean/Mazesoba/Storage/Hash.lean) uses 64-bit modular
shifts, XOR and addition. Each prepared lane equals scalar `mix_id`.

### Prefetch targets and command boundaries

[Scheduling](../lean/Mazesoba/Storage/Schedule.lean) models the two
eight-lane buffers for block and staggered schedules. Spans below eight
execute directly. Staged schedules require a grouped ID table. They use
staggered prefetch below 32 commands. Without a supported builtin, the
two-buffer path emits no hints. A missing required lane produces a fault.

For longer spans with prefetch support, the staged planner rotates three
eight-lane blocks. [`Staged.plan_exact`](../lean/Mazesoba/Storage/Staged.lean)
compares it to a specification that reads commands individually. It proves
the exact warmup of the second block, hint order, hashes, full cancel IDs
and command boundaries, including partial tails. The current command can
trade without changing which hints are issued.

| Future command | [Resolution](../lean/Mazesoba/Storage/Prefetch.lean) in the current book |
|---|---|
| +16, either command | Prefetch the home group. |
| +8, cancel | Prefetch the slot of the first matching fingerprint in that group, if present. A collision can select a different live order. |
| +4, cancel in three-stage mode | Look up the candidate again. On a full ID match, prefetch the predecessor and successor in order, omitting absent links. Append the level only at the head or tail. A singleton produces just the level. |

`homeCandidate_first` equates the bit scan to an increasing scan of the
twelve payload bytes. `homeCandidate_safe` proves that the slot is live
even on a fingerprint collision. `matched_links`, `mismatch_skips_links`,
`neighbor_iff` and `level_iff` specify the full ID check and the exact
targets. Lean represents an order's level field by the row for its side
and price. It reads the stored FIFO links in that row.

[`readyTrace`](../lean/Mazesoba/Storage/Ready.lean) checks the C++ schedule
and index combination and returns both the execution report and a separate
trace. Each hint records an ordered list of addresses, possibly empty.
`readyTrace_correct` proves that erasing the addresses recovers the complete
plan, every target is live and in bounds at issue time, and the commands
produce the specified events and a represented final book. `ready_partition`
gives equality of the entire report with direct execution, including the
storage state. The [tracked dispatcher](../lean/Mazesoba/Storage/WindowReady.lean)
uses the same resolver after each sampling and window update.
`tracked_prefetch_safe` checks targets against that updated state.

These statements use logical addresses in the flat and shared pools.
The [address replay](#prefetch-address-replay) checks the C++ implementation
separately. Object lifetimes, exclusive blocks, compiler lowering and cache
effects remain outside the proof.

## Sliding windows

The [window implementation](sliding-window.md) changes how an existing
price level is found. The logical transition and snapshot format stay the
same. The proofs take the book immediately after a command as their input.

1. [Dense addressing](../lean/Mazesoba/Storage/Dense.lean) proves the
   one-subtraction rule for an arbitrary positive width and the 64-bit
   intermediate bound. Prices retained across a move stay in the same
   physical cell. A simultaneous exit and entry can reuse one slot.
   [Price order](../lean/Mazesoba/Storage/Price.lean) proves that splitting
   a physical walk at the head restores price order on both sides.
   `Bitmap.pop_circular` justifies continuing from the cleared best bit.
2. [Movement](../lean/Mazesoba/Storage/Window.lean) minimizes the distance
   to the target and each live key's next change of membership. The
   resulting step makes progress without overshoot, changes at most one
   key each way and preserves routing for every other key. With an unchanged
   set of `N` distinct live prices, the remaining number of possible
   crossings decreases on every step short of the target. `catch_up`
   bounds the total by `2*N + 1`, including a final empty jump.
3. [Refinement](../lean/Mazesoba/Storage/WindowRefinement.lean) uses the
   strict spread from `Rep` to prove that the first nonempty side in the
   chosen direction gives the global band extremum. `nearest_travel` gives
   the same distance as scanning all prices. `migration_preserves_rows`
   decodes the three bands after the edge edits. `migration_refines`
   then follows the original level IDs through the stored FIFO queues
   and recovers the original best row and logical order sequence.
4. [Physical cell edits](../lean/Mazesoba/Storage/WindowCells.lean) model a
   shared array from physical slot to optional level ID and a stored bitmap
   image per side. `edit_cells` and `edit_mask` clear the outgoing slot
   before setting the incoming one. `step_visit` walks the resulting bitmap
   words and reads the resulting slots. It returns exactly the dense portion
   of the decoded price sequence, including opposite-side slot reuse.
5. [Sparse edits](../lean/Mazesoba/Storage/WindowTrees.lean) prove that
   neither edge skips a live price. For each of the four trees, `edit_tree`
   either keeps the original tree, pops the nearest endpoint with
   `Sparse.pop_ok` or inserts a fresh row with `Sparse.put_ok`. Both tree
   kinds preserve the required row partition and structural invariants.
   Removing an incoming level first leaves room for the outgoing one.
6. [Tracking](../lean/Mazesoba/Storage/Tracking.lean) models the success
   clock, midpoint, clamping, confirmation streak, retargeting, reversal and
   pauses. `idle` and `countdown` justify deferring quote reads with no
   streak or target. `maintenance_refines` composes the zero-or-one-step
   policy with the row and queue proof. Rejections preserve the tracker.
   Width zero is a separate no-movement case. The
   [compact tracker](../lean/Mazesoba/Storage/TrackingState.lean) stores
   a countdown, a confirmation count and one price. `Tracker.complete_eq`
   proves that decoding the result of each command gives the explicit
   control state, even when a reversal starts a new streak or the target
   is zero.
7. [Combined storage](../lean/Mazesoba/Storage/WindowStorage.lean) starts
   with `fixed_store`, which reuses an existing hybrid index at head zero.
   `step_refines` and `adaptive_store_refines` walk the edited trees and
   bitmap images, fetch the rows by level ID, and follow the unchanged
   stored queues. They recover both cached best rows and both logical
   order sequences. `store_entries` counts the actual post-edit forest.
   `store_budget` applies the shared arena bound with room for the two
   nodes of a root split.
8. [Changing execution bounds](../lean/Mazesoba/Storage/WindowProjection.lean)
   connects the circular store to the storage interpreter. `physical_ok`
   gives an equivalent physical view of its occupied cells at the current
   head. After a move, `project_rep` reads the edited sparse trees, bitmap
   words and slots. It expresses dense positions as logical offsets for
   the next command, preserves the edited sparse shapes and leaf links,
   and reconciles the arena count. It proves `Rep` at the new bounds
   with unchanged order and level pools, ID bindings, hints, queue links,
   items, cached best rows and ordered level IDs. `reframe_step` uses
   this representation as the next command's input.
9. [Command completion and batching](../lean/Mazesoba/Storage/WindowReady.lean)
   drive the compact tracker from the interpreter's post-command best
   quotes and result. `prices_step` proves that one key per level gives
   the same movement as scanning every logical order, including duplicates.
   `tracked_refines` executes a finite log with changing bounds. It
   compares all trades, results, the final represented book, frame and
   tracker with a sequential logical run. `tracked_partition` proves that
   scheduling prepared hashes across arbitrary spans preserves the result,
   including the sampling phase and any pending target.
10. [Manual steps and recovery](../lean/Mazesoba/Storage/WindowLifecycle.lean)
    connect the same representation to snapshots. `manual_continue`
    proves that capture and any subsequent command sequence agree with
    the original book, including a disabled window or invalid target.
    `rollback_tracked` preserves the original logical book, frame and
    compact tracker on failure. `migrate_tracked` preserves the destination
    frame and resets sampling on success. `tracked_restart` compares two
    adaptive configurations across a checkpoint. Continuing the source
    and resuming the destination through different batch schedules yield
    the same public observations and the unique legal event history. The
    joint trace also agrees with `wRun` over bounded integers.

The coordinate changes in this proof express the same bitmap contents in
physical and logical order. The C++ implementation updates the actual
ring in place. The proof treats node slots up to renaming, with the
pool accounting described below. It does not verify machine code or
predict performance.

The [window exporter](../tests/lean_window.cpp) and [Lean checker](../lean/WindowCheck.lean)
compare **43,916 records**. The 44 headers describe 24 manual cases with
3,072 steps and 20 adaptive cases with 40,800 commands. The manual oracle
scans every live price and checks the head, bounds, counts, status, extrema
and full level-ID walk. For adaptive cases the checker reads the actual
input commands using the [shared protocol](../lean/Mazesoba/Trace.lean).
It executes the logical, bounded and storage models. It derives quotes,
occupied prices and tracking decisions independently of C++. Every command
checks the trade stream, result, full FIFO sequence, both bests, lookup
of the command ID, current start and optional target. The storage execution
also checks node counts, placement, snapshot order and both extremes
of each side's index.

The traces include 80 multi-level sweeps with eight or nine trades,
40 rejections at capacity and 54 pending targets at zero. Ten negative
controls corrupt a movement, crossing count, level ID, tracked start,
status, quote, FIFO quantity, ID lookup, maker ID or pending zero target.
The checker must reject each at the changed record.

```sh
build/release/tests/mazesoba_lean_window --lean-trace build/windows.txt
lean/.lake/build/bin/windowCheck build/windows.txt
```

## Model boundary

These theorems apply to Lean definitions. Several choices keep them
independent of physical addresses.

- The order pool represents free-mask bytes by a sparse map and the
  empty-block chain by its ordered list of block numbers. Lean checks the
  abstract links and their disjointness from live slots. The C++ layout of
  reused fields, object lifetimes and PMR allocations remain outside the
  proof. The optional exclusive block policy has C++ tests only.
- The price index uses ordered occupied cells, implicit vacant cells and
  a sparse map of bitmap words. ID cells record addresses and live
  bindings. Tags and home positions are projections of the keys. Overflow
  counters and maker hints are stored and updated separately.
- A tree's shape and ordered payload determine its guides and subtree
  contents. The model identifies a leaf split or merge by the first
  changed occupancy when the number of leaves changes. It retains local
  leaf names and links. A B-tree uses this same leaf order to track its
  endpoint caches. Physical node slots may change under a consistent
  renaming. Release chooses a prefix of live slots under that renaming.
- A single leaf executes the column edits directly when it has room.
  Deeper trees use the proved sequence effects of local operations. Their
  shape changes and searches execute on the tree. C++ pointer writes,
  stale bytes and the order of physical copies are outside the model.
- SIMD proofs specify lane semantics. Tests exercise actual instructions,
  compiler lowering, C++ object lifetimes, allocation and memory access.
  No theorem connects the Lean definitions to compiled C++ or guarantees
  a particular latency.
- Construction must succeed. One owner applies totally ordered commands
  with synchronous callbacks. The application owns input scaling, durable
  log positions, checkpoint atomicity, deduplication and publishing trades.
  A checkpoint preserves the supplied order of tied entries. It cannot
  establish their arrival order from other information.

## Differential evidence

The [main oracle](../lean/Main.lean) runs the storage implementation
alongside the logical and bounded models on the [252,232 observations](lean-verification.md#differential-evidence).
The test protocol carries only logical metadata. The oracle picks a
deterministic layout for each case and keeps its storage across commands.
At random-log checkpoints it restores a flat book into shared storage
with a different window and ID policy. It checks the linked snapshot walk,
pool counts, cached best prices, both ends of each index and requested IDs.
Each ready span runs both hash modes and four lane targets, with all four
schedules for grouped books and both legal schedules for linear books.

[Policy checks](../lean/PolicyCheck.lean) run 1,600 restarts entirely in
Lean. Five order storage migrations each cover four field width pairs,
two trees, two window policies, five ID choices and four search targets.
They include flat to shared, shared to flat, automatic to automatic,
automatic to compact and compact to an explicit padded budget. Sixteen colliding
makers fill the source. The suffix tests a duplicate beyond a hole,
wraparound, slot reuse, a sweep with a residual and empty spans. Each of
the 1,280 grouped restores also runs both staged schedules on a 40-command
span that drains, refills and drains the book again. Separate checks cover
compiler fallback, illegal schedules, collisions, endpoints, maximum capacity,
the 33rd home bit, bucket hint fallback and a dense window ending at
`2^128 - 1`. Fault controls include a missing
maker after emission, cyclic FIFO and leaf links, lost leaf endpoints,
stale hints, invalid slot releases, counter overflow, missing hash lanes,
a lost partial-block bit and a free mask hiding a live order.

### Prefetch address replay

The [C++ exporter](../tests/lean_prefetch.cpp) observes the pointer passed
to the prefetch builtin through a test-only hook. It uses PMR allocation
bases and element sizes to convert pointers into group, order and level
indices. The [Lean checker](../lean/PrefetchCheck.lean) resolves these
targets independently from commands and the current storage model.
The trace retains order, duplicate addresses and command boundaries.
It also checks the callbacks and canonical final book.

The 400 spans cover 25 lengths from 0 to 513, both hash modes, all four
schedules, and flat and shared pools with grouped IDs and bucket maker
hints. The 35,152 commands include a trade between the two cancel probes,
distinct IDs with the same low 32 hash bits, displaced IDs and FIFO reuse.
With prefetch enabled, six negative controls insert an extra group or
a spurious level after an ID mismatch, omit a level, change an order slot,
reverse two neighbours or move an address across a command boundary.
The callbacks and final book remain unchanged in every control.

Run the following after the [full build](lean-verification.md#reproduce).
The verification job saves a failing trace in `build/lean-prefetch.txt`.

```sh
build/release/tests/mazesoba_lean_prefetch --lean-trace build/prefetch.txt
lean/.lake/build/bin/prefetchCheck build/prefetch.txt
```

### Structure replay

The [structure exporter](../tests/lean_storage.cpp) and
[structure oracle](../lean/StorageCheck.lean) compare **225,247 observations
in 36 cases**, or 225,283 records including headers.

| Cases | Observations | Checks |
|---|---:|---|
| Four trees, B+ and B-tree with 64- and 128-bit keys | 14,448 | 14,336 operations with both extrema and live node counts, plus 112 two-way visits. Each tree reaches multiple levels, splits on a hit and contracts to empty. |
| Linear and grouped IDs | 386 | Hashes, live and vacant positions, colliding lookups, erasure, reuse and stored maker hints. |
| Nine bitmap widths from 0 to 16,777,217 | 95 | C++ extrema after each action. Lean also checks the changed word path and both walks against the occupied indices. |
| 21 shared order pools | 210,318 | 122,652 acquisitions, 87,645 releases and 21 resets. The oracle derives each returned slot from its own state and the input tail. |

The allocator traces cover all eight final-block lengths, physical slots
above the live order limit, bitmap borrowing across word and layer
boundaries, a live tail with a pending reservation, a second release
before reuse, and clearing before reopening.
They include a compact 32,777-slot pool. The full book oracle also checks
the logical results across commands.

After every tree record the oracle follows both directions of the leaf
chain. It also assigns each leaf to the arena twice, using the current and
reversed slot order, and resolves each name against the live pool.

The [job](../lean/verify.py) checks coverage and deliberately corrupts
a node count, an endpoint, a vacant position, a maker hint, a bitmap
extremum, a slot budget, a borrowed lane, a release count and the slot
returned for a pending vacancy. Each
discrepancy must fail at the modified record. On a genuine
structure mismatch it saves `build/lean-structures.txt`. To regenerate and
replay just this part after the [full build](lean-verification.md#reproduce),
run the following from the repository root.

```sh
build/release/tests/mazesoba_lean_storage --lean-trace build/structures.txt
lean/.lake/build/bin/storageCheck build/structures.txt
```

## Revisions and checks

### Staged prefetch

Lean 4.19.0 checked 438 required theorems, audited 3,666 theorem declarations
and ran 1,600 policy restarts. The exporters matched 225,283 storage records,
43,916 window records and 252,232 public observations.

The [address replay](#prefetch-address-replay)
matched 32,208 group, 3,312 order and 744 level targets in each of the GCC
14.2 Release, AVX2, native AVX-512 and ASan with UBSan builds. Each build
rejected all six negative controls. All 13 Release CTest cases passed.

In a separate C++ build, removing the level prefetch left every callback
and final book unchanged across the 400 spans. The checker detected the
first missing level at command index 10 of span 319. The expected targets
were group 1, orders 3 and 2, then level 0.

### Sliding window verification

Lean 4.19.0 checked 415 required theorems and audited 3,504 theorem declarations
in a clean build. The policy checker covered 1,600 restarts, maximum capacities
and fault controls. The exporters matched 225,283 storage records, 43,916
window records and 252,088 public observations. See the
[test and benchmark report](sliding-window.md) for the C++ checks.

### Shared block fast paths

A clean Lean 4.19.0 run of `python3 lean/verify.py --clean` checked 310
required theorems and audited 2,857 theorem declarations. The policy
check covered 1,600 restarts, maximum capacities and fault controls.
The C++ comparison matched 225,283 structure records and 252,088 public
observations. The job also rejected a deliberately misreported allocation
with one reserved slot and a live tail.

All CTest cases passed under GCC Debug, Release, native, ASan with UBSan,
and Clang 21 Release. Each produced an identical structure trace.
Valgrind Memcheck found no errors or leaks in the block tests or structure
exporter. The Memcheck trace also matched byte for byte.

### Original shared block verification at `e439d0e`

A clean [verification job](lean-verification.md#reproduce) with Lean 4.19.0
checked 302 required theorems and audited 2,831 theorem declarations. It
covered shared allocation, logical execution and equivalence with flat
storage. All 11 Release tests passed.

The extended structure exporter produced identical
traces under GCC Release, GCC native, Clang 21, the sanitizer build and
Valgrind Memcheck. Memcheck reported zero errors and zero bytes in use at
exit.

### Original phases 5 and 6

The [engine baseline](https://github.com/wineway/mazesoba/tree/95bcd231962ff625d84044bff2e79e45e47421d1)
and the original verification revisions below have identical `include/`
trees. These historical checks predate shared order blocks.

| Source revision | Contents |
|---|---|
| [Streaming](https://github.com/wineway/mazesoba/commit/d82bf83ee7c4fa5ad2859a91e3345608e5a07dae) and [restore](https://github.com/wineway/mazesoba/commit/92b347c93df875bba6c84cccd264a0baed74a222) | Concrete loop contract, single-command simulation and loading. |
| [History](https://github.com/wineway/mazesoba/commit/4ef6e1b616bc93813216941be2a187df3c261dc8) | Default book, ready spans and cross-policy restart. |
| [Differential drivers](https://github.com/wineway/mazesoba/commit/fd6660154b6bd20e12b5bad1e83610628c9dac9a) | Public and structure observations and the policy matrix. |
| [Storage fields](https://github.com/wineway/mazesoba/commit/5d5a16c44bfb28848df8e338634cde8c3db213ee) | Maintained ID fields, FIFO links, node pool and bitmap words. |
| [Leaf state and addresses](https://github.com/wineway/mazesoba/commit/7c3c0f49fe800ff38ffaa7b3fab1a2833111e6e3) | Leaf chains, cached extrema, shared arena placement and fault controls. |
| [Combined phases 5 and 6](https://github.com/wineway/mazesoba/commit/5ea1c74036cb262cec071697e937b4686e06a00f) | Final proof and test sources with explicit C++ exporter dependencies. |

The verification host ran Linux x86-64 on an Intel Core i7-11700T with
AVX2 and AVX-512F. The toolchain was Lean 4.19.0 (`6caaee842e94`), Lake
5.0.0, Python 3.14.4, CMake 4.2.3, Ninja 1.13.2 and GCC 15.2.0.

- Both [clean jobs](lean-verification.md#reproduce) passed, one with
  Release flags and one with `-march=native`. The [audit](../lean/Audit.lean)
  checked 269 required theorems and the transitive dependencies of 2,660
  theorem declarations, including generated declarations. Only `propext`,
  `Classical.choice` and `Quot.sound` are allowed. Both presets passed
  all ten regular C++ tests and the comparisons available at that revision.
- Separate runs on temporary copies of the audit rejected an added axiom,
  an indirect dependency on a foreign axiom, a placeholder proof and
  a theorem proved by native evaluation.
- The structure exporter produced byte-identical traces with Clang 21.1.8
  native, GCC targeting x86-64-v3, GCC AddressSanitizer and
  UndefinedBehaviorSanitizer with leak detection disabled, and Release
  under Valgrind Memcheck. Each trace matched the Lean structure oracle.
  Memcheck reported zero errors and zero bytes in use at exit.
- The separate [C++ SIMD replay](../tests/simd_replay.cpp) passed 34
  paired runs, 20,975,552 commands and 6,291,456 trades per preset. This
  includes million-order workloads and five generated traces. The totals
  exclude optional external traces.

To repeat the large replay with the native preset, run the following
from the repository root. Use `release` in the build commands and binary
path to repeat it with Release flags.

```sh
cmake --preset native
cmake --build --preset native --target mazesoba_simd_replay
PYTHONPATH=benchmarks python3 - <<'PY'
from pathlib import Path
from simd_matrix import lifetimes, wide_prices

d = Path("build/lean-streams")
d.mkdir(parents=True, exist_ok=True)
lifetimes(d / "fifo.csv", True)
lifetimes(d / "levels.csv", False)
for name, n in [("random", 0), ("ties-2048", 2048), ("ties-8192", 8192)]:
    wide_prices(d / (name + ".csv"), n)
PY
build/native/tests/mazesoba_simd_replay build/lean-streams
```
