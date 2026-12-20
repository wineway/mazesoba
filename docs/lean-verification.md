# Lean verification of the matching rules

The [first milestone](lean-proof-plan.md) covers phases 0 through 4 for one
instrument. The main theorem is [`checkpoint_history`](../lean/Mazesoba/Proofs/Milestone.lean).
Start with a well-formed book and a finite sequence of commands whose values
fit their fields. Pick **any** command boundary for a checkpoint and split
the remaining commands into any number of ready spans, including empty ones.

The theorem establishes that the checkpoint restores successfully, the final
book is well formed, and there is exactly one legal history. It contains one
result per command and every trade in order. The final book and complete
event stream agree with uninterrupted execution on fixed-width words.
The hypotheses permit invalid sides, zeros, duplicates, unknown cancels,
full books and ID reuse. They do not require the commands to succeed.

The first milestone uses executable natural-number and fixed-width models.
[Phases 5 and 6](lean-storage-verification.md) add a storage model and prove
that its streaming executions agree with the same rules. Differential tests
compare the C++ engine and its independent map-and-deque reference with
the models. A proof about compiled C++ would also need a checked connection
to the implementation, memory model and compiler.

## Reproduce

Use [Lean 4.19.0](https://github.com/leanprover/lean4/releases/tag/v4.19.0)
with its bundled Lake, Python 3 and the [C++ build tools](../README.md#build-and-test).
The [toolchain file](../lean/lean-toolchain) selects this release under elan.
A standalone installation also works with its `bin` directory on `PATH`.
The proof package uses only Lean and Std. No Lean files or libraries enter
the public headers, the matching path or the default C++ build.

Run these commands from the repository root.

```sh
python3 lean/verify.py --clean
cmake --build --preset release
ctest --preset release
```

The [verification job](../lean/verify.py) checks the version, rebuilds the
Lean library and test executables, audits assumptions, checks policy restarts,
configures the Release preset and builds six C++ exporters. Allow about
1 GiB under `build/` for temporary traces, in addition to the build products.
The job checks that checkpoints match preceding observations before splitting
the largest trace into independent cases at book resets. It runs up to eight
oracle processes in parallel. The last two commands run the regular C++ suite.

For the proofs alone use `python3 lean/verify.py --proofs-only --clean`.
For an existing CMake build with tests and Python available, the optional
`verify_lean` target runs the full job with that build's compiler and flags.

```sh
cmake --preset native
cmake --build --preset native --target verify_lean
```

The [audit](../lean/Audit.lean) checks that the root imports every library
module, requires 438 named theorems and type-checks 52 central statements.
It prints the assumptions of 70 representative theorems and checks
transitive dependencies throughout the library. The only permitted axioms
are `propext`, `Classical.choice` and `Quot.sound`. A missing theorem, an
extra axiom, a placeholder proof or a proof relying on native evaluation
fails the job. Lean's internal unsafe compiler specializations are excluded
from the declaration scan. They cannot justify a theorem.

## Read the proof

The [configuration](../lean/Mazesoba/Types.lean) uses independent 64- or
128-bit price and quantity fields. Precision ranges from 0 to 19 or 38
respectively. IDs are unsigned 64-bit values including zero. The configured
capacity ranges from 1 to `2^32 - 1`. All values arrive in scaled integer
units. `Fits` checks representability separately from business rules.

The [executable step](../lean/Mazesoba/Step.lean) walks the opposing side
from its best order. It recurses only after removing a maker. A partial fill
changes the head and stops. It proposes the final book before deciding
capacity. The independent [`Legal` relation](../lean/Mazesoba/Rules.lean)
charges each eligible maker against the sum of the **original** quantities
ahead of it. For incoming quantity `Q`, maker quantity `m` and that sum `p`,
the allocation is `min(m, max(0, Q - p))`. The relation computes capacity
from the starting book and the presence of an eligible maker.

| Property | Statements and proof files |
|---|---|
| Canonical books | [`empty_wf`](../lean/Mazesoba/Book.lean) and [`group_canonical`, `flatten_group`, `group_flatten`](../lean/Mazesoba/Levels.lean) relate best-first lists to strictly ordered, nonempty FIFO levels. |
| Price and time priority | [`enqueue_fifo`](../lean/Mazesoba/Proofs/Queue.lean) inserts after ties. [`sweep_prefix`, `sweep_maximal`, `sweep_remainder`](../lean/Mazesoba/Proofs/Sweep.lean) establish allocation equality and the surviving suffix. [`maker_prefix`](../lean/Mazesoba/Proofs/Priority.lean) fixes both IDs and execution prices. |
| Capacity and rejection | [`capacity_iff`, `room_after_fill`](../lean/Mazesoba/Proofs/Capacity.lean) show that a valid fresh order fails for capacity exactly when a full book has no eligible maker. [`reject_atomic`](../lean/Mazesoba/Proofs/Step.lean) preserves the book with zero quantities and no trades. |
| Individual commands | [`step_iff_legal`, `unique_step`, `step_wf`](../lean/Mazesoba/Proofs/Step.lean) give the unique output and preservation of invariants. [`accepted_priority`, `accepted_conserves`, `cancel_exact`, `cancel_unknown`, `cancel_reuse`](../lean/Mazesoba/Proofs/Conservation.lean) cover execution order, taker and per-maker volume, live IDs and immediate reuse. |
| Snapshot validation | [`ValidSnapshot`](../lean/Mazesoba/Proofs/Layout.lean) specifies the header and layout independently of [the validator](../lean/Mazesoba/Snapshot.lean). [`restore_iff_valid`, `restore_success`, `restore_capture`, `restore_failure_unchanged`](../lean/Mazesoba/Proofs/Snapshot.lean) prove acceptance, both round trips and atomic failure. |
| Logs and callbacks | [`log_correct`, `every_prefix`, `exactly_one_result`, `run_append`, `restart_prefix`, `ready_partition`, `prefetch_inert`](../lean/Mazesoba/Proofs/Replay.lean) lift the command relation to histories, including silent hints and rejected commands. |
| Bounded arithmetic | [`wStep` and `wRun`](../lean/Mazesoba/Bounded.lean) operate on `BitVec` fields. [`sweep_safe`, `remaining_le`, `decode_step`, `decode_run`](../lean/Mazesoba/Proofs/Bounded.lean) justify each subtraction and show agreement with natural numbers. [`encoded_run`, `widths_agree`, `capture_count_fits`, `cross_width_restore`](../lean/Mazesoba/Proofs/Widths.lean) cover encoding, common inputs and header limits. |

Aggregate volume and list lengths use natural numbers, including the
hypothetical proposal with `N + 1` orders. Width agreement compares scaled
values and requires equal capacity and representability on both sides.
Equal precisions give those values the same economic meaning. A snapshot
with a different price or quantity width remains incompatible.

## Differential evidence

Each C++ policy checks the same reference results, trades and canonical
orders. The exporters write one shared observation per width pair for the
finite and random cases. The [Lean oracle](../lean/Main.lean) reads actual
C++ inputs, checks field ranges before conversion, then compares the logical,
bounded and storage executions with the C++ observation. It checks exact order
and values, including the full book, best prices and queried IDs. A ready span
checks all callbacks and the book at the span boundary. Snapshot errors are
compared directly against the engine because the reference has no restore API.
The [prefetch address](lean-storage-verification.md#prefetch-address-replay),
[structure](lean-storage-verification.md#structure-replay) and
[window](lean-storage-verification.md#sliding-windows) checks run separately
from the observations counted below.

| Driver | Coverage in one run | Observations |
|---|---|---:|
| [Exhaustive](../tests/exhaustive.cpp) | 397 canonical states times 39 commands times four width pairs, with a restore and a command per edge | 123,864 |
| [Differential](../tests/differential.cpp) | Seeds `0xc001` through `0xc004`, capacities 1, 13, 128 and 257, 128,000 commands and 16 checkpoints | 128,016 |
| [Recovery and boundaries](../tests/lean_replay.cpp) | 38 restores, 250 ready spans and 64 commands at numeric and validation boundaries | 352 |
| **Total** | Each restore, individual command or complete span counts once | **252,232** |

Each of the 15,483 logical edges runs under 18 [C++ policy combinations](../tests/policies.hpp)
per width pair. The job checks the exact command set for every state, all
three ID queries, and the following distributions per width pair.

| Accepted | Cancelled | Duplicate ID | Unknown ID | Capacity exceeded | Zero trades | One trade | Two trades |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 2,628 | 756 | 9,072 | 435 | 2,592 | 13,467 | 1,776 | 240 |

The [five-command example](../lean/Mazesoba/Example.lean) exercises all 21
checkpoint and suffix split pairs across a hybrid B+ tree with linear IDs
and a tree-only B-tree with grouped IDs. Other cases exercise all restore
errors, late failures, overlapping defects, both hash modes and all four hint
schedules at lengths 0, 1, 7, 8, 9, 15, 16, 17, 31, 32, 33, 64 and 65. Numeric cases include
zero, one, both sides of `2^64` in wide fields and each maximum. Negative
controls reverse two equal-price fills without changing the totals or final
book and check that unrepresentable input fields fail before conversion.

### Replay a disagreement

The [test protocol](../tests/lean_trace.hpp) uses decimal unsigned integers.
`V1` starts an empty book with both precisions, both widths and capacity.
`S` restores a snapshot, `L` submits a limit, `C` cancels and `A` groups commands
into one ready span. The text after `|` records trades (`T`), results (`R`) or
a snapshot status (`E`), followed by the canonical book (`B`) and optional
lookups (`F`). This format is private to the tests.

```sh
build/release/tests/mazesoba_lean_replay --lean-trace build/replay.txt
lean/.lake/build/bin/oracle build/replay.txt
```

On an oracle mismatch the job saves the failing case through its first
divergence in `build/lean-failure.txt`. It also tries replacing the prefix
with the last matching snapshot. It keeps `build/lean-reduced.txt` only if
the shortened replay produces the same discrepancy. On a C++ command or
ready-span mismatch the driver emits the last common book and the two
observations. The job replays `build/lean-engine.txt` and
`build/lean-reference.txt` separately to identify which agrees with Lean.
Pass any saved file to the oracle command above. Keep confirmed regressions
as small deterministic cases in the corresponding C++ test.

## Revisions and assumptions

The following results describe the first milestone. See the
[storage report](lean-storage-verification.md#revisions-and-checks) for
the combined job and current revisions.

The [baseline](https://github.com/wineway/mazesoba/tree/1e48ebc9c079dadf1173dd07348b9aa7e7e5c146)
contains the matching engine used for this milestone. The implementation
leaves `include/` unchanged. The verification environment was Linux x86-64
with Lean 4.19.0 (`6caaee842e94`), Lake 5.0.0, Python 3.14.4, CMake 4.2.3
and Ninja 1.13.2. GCC 15.2.0 Release, GCC with `-march=native` and Clang
21.1.8 Release each passed all ten C++ tests and matched the 252,088
observations in the original suite. The GCC AddressSanitizer and UndefinedBehaviorSanitizer
build passed all eight core tests with leak detection disabled. In a
separate run, Valgrind Memcheck 3.26.0 reported zero errors and no bytes
in use at exit for all three Release drivers.

| Phase | Source revision |
|---|---|
| 0 and 1 | [Book, executable step and test protocol](https://github.com/wineway/mazesoba/commit/f713ed109eb65f83fee2e161a74ddbd6bc9686cd) |
| 2 | [Allocation relation and command proofs](https://github.com/wineway/mazesoba/commit/914b8a52afc9077f4be2b79e1188d475632a343e) |
| 3 | [Snapshot and replay proofs](https://github.com/wineway/mazesoba/commit/56115b4207d6b5f26b23cad2ef90441fcb346f85) |
| 4 | [Word model and checkpoint theorem](https://github.com/wineway/mazesoba/commit/8a5182506d26ed21cd93b130feee4771f768217c) |
| Audit | [Canonical levels, ID reuse and assumption checks](https://github.com/wineway/mazesoba/commit/81362c9feefddacb67fc5082f8d257d0d3924e2e) |
| Acceptance | [Verification job and C++ diagnostics](https://github.com/wineway/mazesoba/commit/3947fe021508d7f0d0bc142e235a5a3dccaccae8) |

The application owns scaling, total command order, deduplication, atomic
checkpoint storage with its log position and publication of trades.
Snapshots preserve the supplied FIFO order. A valid permutation within an
equal-price queue cannot be detected from that snapshot alone. The models
assume a single owner and synchronous callbacks. Hints preserve the matching
state and each command reads the current book. The [storage model](lean-storage-verification.md#prefetch-targets-and-command-boundaries)
also checks the ordered targets of each hint at its command boundary.
C++ memory safety, allocation behavior and latency remain separate implementation checks.
