# Lean verification plan

**Phases 0 through 6 are complete for the Lean models.** The
[matching rules report](lean-verification.md) covers phases 0 through 4.
The [storage and execution report](lean-storage-verification.md) covers
phases 5 and 6, including the boundary between the proofs and C++ tests.
Both reports record revisions, reproduction commands and assumptions.
The baseline at
[69bde36](https://github.com/wineway/mazesoba/tree/69bde3675eb86104fa96da4f115ebbb77f8dd5de)
provided the [mathematical semantics](semantics.md),
[executable C++ reference](../tests/reference.hpp) and C++ tests.

**First milestone.** Prove the observable behavior of a single book for every
finite log of GTC limits and cancellations. Include full books, malformed
commands, ID reuse, recovery at any command boundary and arbitrary ready spans.
Use the same executable Lean function in the proofs and the C++ comparison.
Keep Lean outside the library and the matching path.

| Phase | Depends on | Deliverable and acceptance criterion |
|---|---|---|
| 0 | Baseline | Pin Lean 4 and build an isolated package. Prove the empty book valid. |
| 1 | 0 | Implement `step` and compare every transition in the small C++ domain. |
| 2 | 1 | Prove single-command correctness, including price-time priority and rejection atomicity. |
| 3 | 2 | Prove snapshot validation, recovery and event equality at every prefix. |
| 4 | 2, 3 | Prove bounded arithmetic and equivalence on common inputs for all four width pairs. Close the first milestone. |
| 5 | 4 | Prove a Lean model of the default storage and control flow refines `step`. |
| 6 | 5 | Discharge the same contracts for the alternative indexes and SIMD algorithms. |
| [7](#phase-7-model-simd-intrinsics) | 6 | [TODO](../TODO.md#lean-verification) — Prove that SIMD intrinsic sequences refine the phase 6 lane models. |

Phases 0-4 establish the rules. Phases 5-6 establish properties of explicit Lean
models of the algorithms. Differential tests check the shipped C++ against these
models. A theorem about the compiled engine would additionally require a checked
connection to the C++ source or generated code, including its memory semantics.

## Phase 0. Fix the observable contract

Add a [Lake](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/)
package under `lean/` with an exact release in `lean-toolchain`, a
`lakefile.toml` and a root import `Mazesoba.lean`. Start with Lean and Std.
Keep the executable test driver separate from the definitions and proofs.
Module names below are relative to [`lean/Mazesoba/`](../lean/Mazesoba/).

- **`Types.lean`.** Mirror [public fields](../include/mazesoba/types.hpp).
  Keep price and quantity distinct, in already scaled integer units. Let
  `CfgOK` require independent 64/128-bit widths, precision from 0 through
  19 or 38 respectively, and `1 <= N <= 2^32 - 1`. IDs include 0 and
  `2^64 - 1`. Model raw sides as bytes, including invalid values. A command
  that fits its field widths may still have zero price or quantity.
- **`Book.lean`.** Use two flat lists of resting orders, bids descending
  and asks ascending. List order within an equal-price run is FIFO. Grouping
  runs recovers the maps of nonempty queues in the semantics. Prove grouping
  and flattening inverse on canonical books. Define `WF cfg s` by ordering,
  positive in-range prices and quantities, unique 64-bit IDs across both
  sides, at most `N` orders and every bid strictly below every ask. Prove
  `empty_wf`.
- **Observations.** Derive `size`, `empty`, `find`, both best prices and
  `visit_orders` from the lists. Compare an ordered list of trades followed by
  one result per command, including rejections. For `apply` the result is the
  return value. For `apply_ready` it is a callback. Compare state at command
  boundaries under the [single-owner callback contract](../README.md#place-and-cancel-orders).

Use `Nat` for values and aggregate volumes. Keep `Fits cfg c` separate from
semantic validation so the main theorem quantifies over rejected commands too.
Construction succeeds before the first command. The caller owns scaling,
ordering, deduplication, persistence and scheduling.

## Phase 1. Build an executable oracle

In `Step.lean` implement validation, cancellation, stable insertion after equal
prices, and a sweep over the opposing list. Recurse on its tail only when the
maker is removed. A partial fill changes the head and stops. This bounds
sweep iterations by the opposing list length even at maximum 128-bit quantity.
Define `step cfg s c` to return the new book, result and ordered trades. Decide
capacity from the proposed final order count and discard the entire proposal
on failure. Phase 2 connects this to the streaming loop in
[`order_book.hpp`](../include/mazesoba/order_book.hpp).

Use this first example in Lean and C++. Start with capacity two and asks
`(id, price, remaining) = [(2,2,2), (0,2,1)]` in that order. Every buy has ID 1.
Trade tuples are `(maker, taker, price, amount)`.

| Command | Trades in order | Result, filled, remaining | Resting orders after the command |
|---|---|---|---|
| Buy 1 at 1 | None | `capacity_exceeded, 0, 0` | Both asks unchanged |
| Buy 1 at 3 | `(2,1,2,1)` | `accepted, 1, 0` | Asks `[(2,2,1), (0,2,1)]` |
| Buy 3 at 3 | `(2,1,2,1), (0,1,2,1)` | `accepted, 2, 1` | Bid `[(1,3,1)]` |
| Cancel ID 1 | None | `cancelled, 0, 0` | Empty |
| Cancel ID 1 | None | `unknown_id, 0, 0` | Empty |

The second buy leaves its ID free. The third buy must fill the partially
filled head before ID 0, then rest at its own limit. In phase 3 repeat the
example from each of the six snapshot boundaries. Split the remaining log
into two spans in every possible way, including empty spans. These 21 cases
should also agree when restoring from hybrid B+ with linear IDs into a
tree-only B-tree with grouped IDs.

### Compare three independent executions

Add a test-only C++ driver and a Lean executable. Feed both the same versioned
line records containing configuration, initial canonical entries and commands.
Use exact unsigned decimal integer strings for values including 128-bit maxima.
Allow raw side bytes, zeros, explicit snapshot headers and span boundaries.
The [benchmark parser](../benchmarks/trace.hpp) intentionally rejects some of
these inputs. Keep its format and the production API unchanged.

1. Reuse [`exhaustive.cpp`](../tests/exhaustive.cpp) with capacity 2,
   IDs 0-2, prices 1-3 and quantities 1-2. The **397** states comprise one
   empty book, 36 singletons and 360 two-order books including both FIFO
   permutations. Each has 36 limits and 3 cancels. Compare all **15,483**
   logical transitions with
   `reference::model` and each [C++ test policy](../tests/policies.hpp).
2. For one pass over the logical domain expect 2,628 accepted, 756 cancelled,
   9,072 duplicate IDs, 435 unknown IDs and 2,592 capacity rejections.
   Exactly 13,467 transitions emit no trade, 1,776 emit one and 240 emit
   two. Use counts to detect missing inputs. Compare exact results, every
   trade, the entire canonical book, best prices and ID queries on each edge.
3. Add invalid fields and boundary values from [`order_book.cpp`](../tests/order_book.cpp).
   Export the actual commands from [`differential.cpp`](../tests/differential.cpp)
   for seeds `0xc001` through `0xc004` so Lean need not duplicate a C++ random
   generator. Record the first divergent prefix, configuration, initial state
   and all three outputs. Minimize the failing log and retain it as a regression.

The reference handles commands and exports orders. It has no snapshot validator
or ready API. For those paths compare Lean with the engine directly, using
repeated reference steps for the expected events where applicable.

## Phase 2. Prove the matching rules

In `Rules.lean` define a relation `Legal cfg s c out` independently of the
recursive sweep. For a valid fresh limit with quantity `Q`, take the maximal
eligible prefix of the **original** opposing list. A buy takes asks at or
below its limit. A sell takes bids at or above its limit. For each eligible
maker `i` with quantity `m[i]` define its allocation using subtraction that
truncates at zero.

```text
before[i] = sum of m[j] over eligible j < i
d[i]      = min(m[i], Q - before[i])
F         = sum of d[i]
r         = Q - F
```

Emit only positive allocations in prefix order at each maker's price. Subtract
them from the corresponding makers, drop exhausted orders and keep the rest
in place. Insert a positive `r` behind all same-price orders unless the
capacity rule rejects the proposal. This formula catches a loop that conserves
volume while skipping a better or older maker. Give validation failures,
capacity rejection and both cancellation outcomes their own rules in `Legal`.
Define none of these cases in terms of `step`.

In `Proofs/Step.lean` assume `CfgOK cfg`, `WF cfg s` and `Fits cfg c`.
Prove the following for both sides using a shared side-dependent price order.

| Theorem | Required statement or proof step |
|---|---|
| `sweep_prefix` | Induct on the opposing list. Trades realize exactly the positive allocations, in order, with the incoming taker ID and distinct maker IDs. Execution prices lie within both limits, nondecreasing for buys and nonincreasing for sells. |
| `sweep_maximal` | If `r > 0` no eligible maker survives. A partial maker stays at the head. Unaffected orders preserve fields and relative order. Trade count is at most the starting opposing order count. |
| `capacity_iff` | For a valid fresh limit, capacity rejection is equivalent to a full book with no eligible maker. If `F > 0` and `r > 0`, at least one maker has left, freeing a slot. If `r = 0` no slot is needed. |
| `reject_atomic` | Check `invalid_side`, `invalid_price`, `invalid_quantity`, `duplicate_id`, then capacity. Every rejection preserves the book, emits no trades and returns both quantities zero. |
| `cancel_exact` | Remove only the live target, or reject with `unknown_id`. Both paths have zero result quantities and no trades. Success decreases volume by the old remainder and permits immediate ID reuse. |
| `accepted_conserves` | `filled = F`, `remaining = r`, `Q = r + F` and `volume s + Q = volume s' + 2 * F`. Each original maker's quantity equals its final remainder plus its fills. The taker is live exactly when `r > 0`. |
| `step_wf` | Preserve uniqueness, ordering, capacity and numeric bounds. Use maximality before inserting a residual to preserve the strict spread. |
| `step_iff_legal` | For every candidate output, `step cfg s c = out` iff `Legal cfg s c out`. Derive existence and uniqueness of a legal output, including its exact trade sequence. |

The key implementation consequence of `capacity_iff` is that once `execute`
invokes the trade sink it cannot subsequently return `capacity_exceeded`.
Prove this again for the streaming control flow in phase 5. A rollback after
an externally visible fill would break the contract.

## Phase 3. Prove snapshots and replay

In `Snapshot.lean` define version 1 capture as a header followed by bids then
asks in list order. Define an independent validity predicate and a left-to-right
validator with the [actual restore error precedence](../include/mazesoba/order_book.hpp).

1. Check `not_empty`, then `incompatible` for version, both precisions, both
   widths or capacity. Check `invalid_count` for disagreement with the entry
   count or exceeding capacity.
2. At the first offending entry check `invalid_order`, `invalid_ordering`,
   `crossed_book` and `duplicate_id` in that order. Include multiple defects
   in a single entry and failures after a long valid prefix.
3. Prove `restore_iff_valid` for an empty compatible target, `restore_capture`
   for any well-formed state, and `restore_failure_unchanged` even for a
   nonempty target. On successful restore, recapture the exact input. Equal
   prices preserve the supplied FIFO order. The snapshot alone cannot detect
   an external permutation within that queue.

In `Replay.lean` define `run` as a fold emitting trades followed by one result
per command. From any well-formed starting book and any finite list of fitting
commands, prove `log_correct` by induction using `step_wf` and `step_iff_legal`.
Every prefix ends in a well-formed book and has exactly one legal event stream.
Prove `run_append`. For any prefix `xs` let `s1` be its final state. Prove
`restart_prefix` for **every** prefix `zs` of the suffix, including the empty one.

```text
restore cfg empty (capture cfg s1) = success s1
run cfg s (xs ++ zs) = (endState, eventsXs ++ eventsZs)
  where (s1, eventsXs)        = run cfg s xs
        (endState, eventsZs) = run cfg s1 zs
```

Derive `prefetch_inert` and `ready_partition` for arbitrary partitions,
including empty spans and rejections. Model hints as silent steps and require
each probe to read the current book. Prove the eight-command scheduling and
hash premises separately in phases 5-6. Exercise sizes 0, 1, 7, 8, 9, 15, 16
and 17 with ID reuse across boundaries in [`ready.cpp`](../tests/ready.cpp).
Replay only the committed suffix. Atomic checkpoint storage, deduplication
and external trade publication remain application responsibilities.

## Phase 4. Relate scaled values to bounded integers

Use [`BitVec`](https://lean-lang.org/doc/reference/latest/Basic-Types/Bitvectors/)
in `Bounded.lean` to model independent unsigned price and quantity words.
Define a second step using word comparisons and subtraction. Prove
`decode_step` by reducing each branch to its `Nat` counterpart. For each
fill show `d <= m` and `d <= remainingBefore <= Q` before subtracting.
Use `r <= Q` for the final `Q - r`. Keep aggregate conservation in `Nat`.

Lift to `widths_agree` by induction on logs with the same capacity, precisions
and representable starting orders and commands. Compare decoded books and
events across 64/64, 64/128, 128/64 and 128/128. Header widths still differ,
so cross-width restore must fail. Check zero, one, both sides of `2^64` in
wide fields and the maximum of each representation. Reject out-of-range
test records before conversion, without inventing engine status codes.

## Phase 5. Refine the default implementation

Start with `order_book<2, 3>`, hybrid B+ tree, linear IDs, scalar node search
and `by_id`. Generalize over valid configurations. Define `Rep cfg impl s` in
`Storage/Rep.lean` by walking live queues, relating all indexes and caches to
them and decoding the resulting orders to `s`. Different free lists and tree
shapes can represent the same book. Require a 32-bit dense width, a representable
last price for any nonempty interval and zero start and width for tree-only
books. Prove `init_rep` for each valid configuration and `observe_rep` for
all public queries and logical capture. Exclude physical memory usage.

The goal for one command in `Storage/Execute.lean` is a forward simulation.
Under the phase 2 hypotheses and `Rep cfg impl s`, prove termination and
absence of invalid slot accesses or pool exhaustion in the modeled operations.
Use an explicit error result for these failures so success is a conclusion.

```text
if step cfg s c = (s', result, trades)
then there exists impl' such that
  exec impl c = success (impl', trades, result)
  and Rep cfg impl' s'
```

First prove the loop against explicit interface hypotheses. Its invariant
relates the emitted prefix, remaining taker quantity, live maker suffix and
available slots. Then discharge each hypothesis with a concrete model.
An uninstantiated interface theorem remains conditional.

| Component | Obligation before composing the default model |
|---|---|
| [Pools](../include/mazesoba/detail/pool.hpp) and FIFO | Partition slots into live, free and unused. Keep `2^32 - 1` outside every valid slot range. Prove acyclic links, unique queue membership, head/tail updates, arbitrary unlink, reuse and clear. Bound live levels by live orders. |
| [Shared order blocks](../include/mazesoba/detail/order_blocks.hpp) | Separate logical capacity and physical slots. Prove safe tail reuse, bitmap borrowing, deferred vacancies and equivalence with the flat pool for every valid budget. |
| [Linear IDs](../include/mazesoba/detail/id_index.hpp) | Prove full-ID lookup and termination despite wraparound. Backward shifts preserve reachability. Recompute the initial bucket from the full hash when the table exceeds `2^32` buckets. Refresh a residual's vacancy after maker deletion. |
| [B+ tree](../include/mazesoba/detail/bplus_tree.hpp) | Prove sorted live prefixes, child maxima, leaf links, split, borrow, merge, root contraction and extremum deletion. A hit may split nodes. Bound transient allocations by `floor(N/(m-1)) + 3R + 2` including root splits. |
| [Bitmap](../include/mazesoba/detail/bitmap.hpp) and [price index](../include/mazesoba/detail/price_index.hpp) | Check the lower bound before subtraction and width before narrowing. Prove one side per shared dense cell from the strict spread. Relate summary bits to nonempty words and `pop_best` to erase followed by best across all three ranges, including zero width. |
| [Book](../include/mazesoba/order_book.hpp) | Prove `rest`, `remove`, the existing-best shortcut, `execute` and `apply_cancel` preserve `Rep`. Prove restore by induction on valid prefixes and clear on rollback. Maintain the current and next hash blocks for scalar `apply_ready`, reading only prepared lanes in partial tails. |

Here `m` is minimum non-root occupancy and `R` is the number of sparse trees
sharing the arena, four for hybrid and two for tree-only. Prove bounds at
each acquisition, including splits on descent before a new level exists.
Lift the simulation through `run_append` to recover all prefix properties.

## Phase 6. Substitute alternative policies

Reuse the [index contracts](semantics.md#index-representations-and-preallocation-bounds)
and replace one component at a time. Prioritize the paths that change which
maker or price can be selected.

1. **Tree-only and [B-tree](../include/mazesoba/detail/btree.hpp).** Prove
   in-order traversal with real internal entries, median promotion,
   predecessor replacement and repairs through a separator. Show the arena
   bound `floor(N/m) + R + 2`. Compare both extrema after every mutation.
2. **[Grouped IDs](../include/mazesoba/detail/grouped_id_index.hpp).** Prove
   that each overflow count equals the number of live probe paths passing
   through that group. An early hole can precede a duplicate. Show deletion
   preserves a saved vacancy for a residual. Relate `by_slot`, `home_lane`
   and `bucket` to full lookup for live makers, including displacement, slot
   reuse, restore and fallback above `2^20` groups.
3. **Node operations.** For [search](../include/mazesoba/detail/node_search.hpp)
   prove the rank equals the number of live keys below the query, independent
   of stale lanes. Cover AVX-512 stop bits, AVX2 lane permutation and NEON
   tails. For [split prices](../include/mazesoba/detail/node_keys.hpp) prove
   lexicographic order of high and low words. Prove [shifts](../include/mazesoba/detail/node_shift.hpp)
   preserve key-slot pairing and change only the destination interval.
4. **SIMD tags and [ready hashes](../include/mazesoba/detail/ready.hpp).**
   Prove tag masks exclude the four counter bytes. Prove each hash lane
   equals `mix_id` modulo `2^64`. Instantiate `ready_partition` for both
   hash modes and all supported prefetch schedules. Compare scalar and SIMD
   models under explicit lane semantics. Check the exact [staged plan](../lean/Mazesoba/Storage/Staged.lean)
   and [live addresses](lean-storage-verification.md#prefetch-targets-and-command-boundaries)
   at each command boundary.

Close each policy with `exec_refines_step` and `restore_refines`. Derive
cross-policy restart equivalence by composing two simulations through the
same logical snapshot. No pairwise proof between every pair of trees, ID
tables and CPU targets is needed.

## Phase 7. Model SIMD intrinsics

**Planned.** Define executable Lean primitives for the x86 and Arm SIMD
operations used by the engine. Specify register widths, lane order, signed
comparisons, mask bits and which memory locations each load or store accesses.
Start with `_mm512_cmpge_epu64_mask`, `_mm256_blend_epi32` and
`_mm512_mask_storeu_epi64`.

Compose the primitives in the order used by the C++ kernels and prove
agreement with the [phase 6 models](lean-storage-verification.md#simd-and-ready-spans).
Cover overlapping loads and stale lanes in node search, key and slot pairing
in masked shifts, exclusion of counter bytes in tag masks and per-lane
equality with `mix_id` in ready batches.

Add the refinement theorems to the [audit](../lean/Audit.lean) and compare
the executable models with native C++ kernels on boundary cases. Document
the assumptions about intrinsic semantics and compiler lowering.

## Acceptance and maintenance

- Use a separate proof job. Run `lake build` inside `lean/` and import all
  completed modules. Check a reviewed list of theorem statements and
  [audit their transitive axioms](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)
  with `#print axioms`. Fail on missing theorems, `sorry`, `admit`, new axioms
  or native-evaluation dependencies. Allow only `propext`, `Classical.choice`
  and `Quot.sound`. Keep interface assumptions visible in theorem statements.
- Run the three-way comparisons and the [C++ suite](../README.md#build-and-test)
  with `cmake --preset release`, `cmake --build --preset release` and
  `ctest --preset release`. Keep [index](../tests/indices.cpp),
  [tree](../tests/tree.cpp), [node](../tests/node_search.cpp) and
  [allocation](../tests/allocation.cpp) tests. Run the separate
  [large SIMD replay](../tests/simd_replay.cpp) for policy changes.
  Native intrinsic behavior, C++ object lifetimes, allocator behavior and
  latency remain empirical checks.
- When a rule changes, update the semantics, relation, executable model and
  fixtures together. When an optimization changes, identify the affected
  representation lemma and rerun the matching differential tests. Record
  the exact source revision, toolchain and remaining assumptions for each
  completed phase.

## Checked endpoints

[Phase 5](#phase-5-refine-the-default-implementation) proves `default_book`
for the standard hybrid B+ tree with linear IDs. The
[shared block extension](lean-storage-verification.md#shared-order-blocks)
proves the current default allocator and its equivalence with flat storage.
[Phase 6](#phase-6-substitute-alternative-policies) uses the same simulation
for all supported policy models. See [the two final statements](../lean/Mazesoba/Storage/History.lean)
and the [audit](../lean/Audit.lean). Run the [verification job](lean-verification.md#reproduce)
after changing either the algorithms or the rules.
