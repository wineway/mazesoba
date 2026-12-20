# Matching engine state transitions

## State and inputs

Fix the price precision `p`, quantity precision `q`, integer widths `w_p` and `w_q` (each
64 or 128 bits), and capacity `N > 0`. A stored price `x` represents `x / 10^p`. A stored
quantity `y` represents `y / 10^q`. Each comparison and subtraction uses operands in the same
integer units.

The mathematical model uses natural numbers. A valid price or quantity with width `w` lies
in the inclusive range `1 .. 2^w - 1`. Order IDs span the full unsigned 64-bit range,
including zero. The caller handles scaling, range checks, and command deduplication. The
order of calls defines the total order of commands for a book.

The state is `S = (B, A)`. The bid side `B` and ask side `A` are finite maps from prices to
nonempty sequences of orders. Each order contains an ID and a remaining quantity. Its
position in the sequence records arrival order at that price.

The state satisfies three invariants.

1. All live IDs are unique and the total number of orders is at most `N`.
2. Every live price and remaining quantity is valid. No price level has an empty queue.
3. If both sides are nonempty, `max(keys B) < min(keys A)`.

The transition function `step(S, c) = (S', result, trades)` produces an ordered sequence
of trades. The mathematical state is independent of the external log position, clock,
allocator, hash table layout, tree type, hybrid setting, and dense range.

An ID prefetch is an identity operation on the state. It issues no result or trade.
Removing all such hints from a replay must preserve every observable prefix. In
particular, a hint cannot reserve a slot or establish that an ID is present or absent.

### Ready commands

For an immutable sequence `c[0..k)`, define `S[0] = S` and
`(S[i+1], r[i], t[i]) = step(S[i], c[i])`. The observable callback stream of
`apply_ready` concatenates each trade sequence `t[i]` followed by exactly one
result `r[i]`. The empty sequence leaves the book unchanged. A rejection emits
its result and processing continues.

Hash preparation must give lane `i` the scalar hash of the ID in `c[i]`. All
hash operations are lane-local unsigned arithmetic modulo `2^64`. A prepared
hash and the address of its initial probe depend only on the command and
fixed table size. The probe itself must use `S[i]`. Induction on `i` then
establishes equivalence with individual calls, including when an earlier
command fills, cancels or reuses the same ID. Partitioning a log at any
command boundary preserves every subsequent result.

The grouped staged schedules may inspect a future cancellation's home
group, candidate order and FIFO links in the current state. These reads
are advisory. A matching tag can refer to another live ID, so the link
stage compares the full ID and skips absent links. Hints never grant a
reservation or carry a slot or a successful lookup across a command.
Normal execution repeats the complete lookup. Hint selection does not
depend on whether the current command will match.

## Cancellation

If the ID is absent, return `unknown_id`. Otherwise remove the unique matching order,
preserve the relative order of all other entries, remove the price level if its queue
becomes empty, and return `cancelled`. A cancellation emits no trades.

Cancellations and all rejections set `filled` and `remaining` to zero. Every rejection
satisfies `S' = S` and produces an empty trade sequence. An ID becomes available for reuse
when its order leaves the book.

## GTC limit orders

Check the side, positive price, positive quantity, and uniqueness of the live ID in that
order. The first failed check returns `invalid_side`, `invalid_price`, `invalid_quantity`,
or `duplicate_id`, respectively.

For a valid order of quantity `Q`, initialize the unfilled quantity `r = Q`.

1. For a buy, select the lowest ask `a` if `a <= limit`. For a sell, select the highest bid
   `b` if `b >= limit`. If there is no eligible opposing level, go to step 3.
2. Take the first order at the selected level. Let `m` be its remaining quantity. Set
   `d = min(m, r)` and append `(maker_id, taker_id, maker_price, d)` to the trade sequence.
   Reduce the maker's quantity by `d`. Remove the maker if its quantity reaches zero and
   remove the level if it becomes empty. Set `r := r - d`. If `r > 0`, return to step 1.
3. If `r > 0`, append the incoming ID and `r` to the tail of the queue at the limit price
   on the incoming side. If the resulting order count would exceed `N`, reject the entire
   command with `capacity_exceeded`. Otherwise return `accepted` with `filled = Q - r` and
   `remaining = r`.

For a valid order arriving at a full book, capacity rejection is equivalent to the absence
of an eligible opposing order. If the first fill leaves the maker live, it consumes all of
`r`. If any quantity remains after matching, at least one maker has left the book, freeing
a slot for the single residual order. The engine can therefore reject for capacity before
emitting any trade.

## Proof goals for Lean

- **Termination and determinism.** Each trade consumes a positive integer `d`, so `r`
  strictly decreases. The best eligible price, queue head, and fill quantity are unique.
- **Conservation.** For an accepted order, `Q = r + sum(d_i)`. Each original maker's
  quantity equals its final remainder plus all fills for that ID. Let `V(S)` sum the
  quantities on both sides. Then `V(S) + Q = V(S') + 2 * sum(d_i)`. A cancellation removes
  exactly the cancelled order's remainder. These totals use mathematical natural numbers.
  The engine avoids maintaining a book-wide total that could overflow.
- **Price and time priority.** Each fill uses the head of the current best eligible
  opposing level. The execution price lies between the two limits, inclusive. Execution
  prices are nondecreasing for a buy and nonincreasing for a sell. Surviving orders at the
  same price retain their relative order.
- **Inductive invariants.** Starting with the empty book, every command prefix preserves
  all three state invariants. When a residual order rests, no opposing price can cross it.
  A cancellation affects only its target. A rejection preserves the entire state.
- **Refinement to bounded integers.** The bound `0 < d <= min(m, r)` keeps both quantity
  subtractions and `Q - r` within range. Matching compares prices directly. For dense
  indexing, check the lower bound before subtracting the range start, then check the
  offset against the width before narrowing it. At identical precisions, all four width
  combinations produce equivalent states and outputs on inputs representable by all four.
- **Representation relation.** Visit each side from best to worst price and each queue
  from head to tail to recover the abstract state. The ID table must map live IDs
  bijectively to live slots. The price index must map active levels bijectively to
  nonempty queues. Bitmap bits must agree with occupied dense slots, and cached best
  prices must equal the abstract extrema. These properties connect the optimized
  implementation to the model.

## Index representations and preallocation bounds

At most `N` orders can be live, so there are at most `N` nonempty price levels. The level
pool reserves `N` slots under every order storage policy. The default flat order pool
also reserves `N` slots. Releasing a slot links it into a free list through the inactive
order link. The next arrival at any price can reuse it.

### Order blocks

The [Lean storage proof](lean-storage-verification.md#shared-order-blocks)
covers the shared pool and its equivalence with flat storage.

Both [block pools](../include/mazesoba/detail/order_blocks.hpp) address an order
by `8 * block + lane` in one contiguous array. Each group of eight starts
on a 64-byte boundary. Live slots remain stable. The tail of a nonempty FIFO
identifies its current block. A new order uses a free lane there, if available.
Otherwise the allocator checks for a reserved slot in shared mode, then tries
a recycled block followed by an unopened block. Reclaiming an empty block uses
the first order's inactive link. FIFO links determine the sequence even when
a new tail occupies a lower lane than its predecessor.

- **Shared blocks (opt-in).** Reserve `ceil(S / 8)` blocks for `N <= S <= 2^32 - 1`
  usable slots. The automatic budget `S = min(ceil(5N / 2), 2^32 - 1)` uses 64-bit arithmetic
  before narrowing, so every supported logical capacity still fits. A nonzero
  `order_slots` overrides `S`. Capacity checks and snapshot headers always use `N`.
  The final mask excludes padding. A bitmap identifies nonempty blocks with free lanes
  across all prices. When all blocks are in use and the tail cannot take an order, the
  bitmap supplies a lane. With fewer than `N` live orders at least one lane must be
  available. When `S = N`, the first removal from a full pool keeps the sole free
  slot separate and still marked occupied. All masks of live blocks are then zero,
  so checking the tail first still consumes this reservation. A second removal
  returns the deferred slot to the masks before freeing its own lane, even when
  both share a block.
- **Exclusive blocks.** Only the owning price can reuse a lane until the block empties.
  Holes outside the current tail block stay idle unless that block becomes the tail
  again or empties. With `k` live orders at most `k` blocks are in use. Reserving `N`
  blocks therefore covers even one order per price. Slot IDs are 32 bits with `2^32 - 1`
  reserved as the sentinel, so `8N <= 2^32 - 1`.

Snapshots store `N` and the logical order sequence. Restoration reconstructs physical
slots according to the target policy. Differential and allocation tests cover these
policies in C++. The Lean model covers the shared and flat policies. Exclusive
blocks are outside the current refinement proof.

### Linear ID index

The default ID table uses the smallest power of two at
least `2N`. A probe must reach either an empty bucket or the complete matching ID. A hash
fragment alone cannot establish equality. Backward-shift deletion moves an entry into a
hole when its circular probe path passes through that hole. It continues to the next
originally empty bucket, keeping all surviving entries reachable.

### Grouped ID index

Reserve `G = bit_ceil(ceil(2N / 12))` groups. Each group stores twelve 32-bit
order slots, twelve tag bytes, and a 32-bit counter. Since `N <= 2^32 - 1`,
`G <= 2^30`. The initial group uses the low bits of the mixed ID. A location
uses four lane bits in addition to the group index. The representation uses a
64-bit size type and every counter is at most the live order count.

For a live ID `x`, let `path(x)` be the circular interval from its initial group
up to, and excluding, its stored group. An entry in its home group has an empty
path. The invariant is

```text
overflow[g] = |{ x in live IDs : g in path(x) }|
```

Initially every count is zero. Insertion increments exactly the counters on the
new path. Deletion clears the tag and decrements precisely those counters using
the still-live order ID. Other entries keep their slots and paths. Each entry's
tag records whether it is displaced and a nonzero fingerprint. The SIMD mask
and the scalar mask must select the same lanes. An external ID lookup must
compare the complete ID on every candidate hit.

A lookup checks the current group before it considers stopping. If its counter
is zero, no live key starting at the search origin can occur later on that
probe path. An empty lane alone cannot justify stopping. Remember the first
vacancy and keep probing until absence is established and a vacancy is known.
Search visits at most `G` groups. At least half the lanes are empty, so a miss
always yields a valid insertion location. If matching removes makers before
the incoming residual rests, that vacancy remains free. Incrementing the full
path for the residual restores reachability even if earlier holes opened.

### Known makers

For a live grouped order slot `s` there is exactly one occupied bucket
`b = 16g + l` whose slot equals `s`, with `g < G` and `0 <= l < 12`.
The FIFO head establishes that the maker slot is live. A tag probe for
this slot must therefore give the same bucket as a lookup by full ID.
The home-lane hint stores `l` only if `g` is the home group. Otherwise it
requests a slot probe. The three-byte hint decodes to `b` whenever
`G <= 2^20`, since then `b < 2^24`. Larger tables always probe by slot.

Insertion initializes this relation for each order, including a residual,
a reused slot and every restored entry. Partial fills preserve it. Removing
another entry never moves `s`. Deleting `s` invalidates the hint at the same
time as the order. Linear deletion moves surviving entries and does not
support these hints.

### Sparse node refinement

For a sorted live prefix `K[0..u)` of capacity `C` and query `x`, define
`r = |{ i < u : K[i] < x }|`. Prove that `0 <= r <= u`, that each live key
before `r` is smaller than `x`, and that each live key from `r` onward is at
least `x`. Equality selects the first qualifying child maximum in a B+ tree
and can resolve a level stored inside a B-tree. All physical cells are
initialized. There is no invariant on the values of inactive keys.

- In the scalar search, the last key of a sorted group of four bounds
  the other three. A maximum below `x` advances the rank by four. When
  the maximum qualifies, counting the smaller keys among the first three
  gives the remaining rank. An incomplete group uses a bounded scan.
- An AVX-512 comparison sets bit `i` for `K[i] >= x`. OR at physical
  offsets makes an overlapping final load idempotent. Setting bit `u`
  bounds the first set bit by `u`, independent of the inactive suffix.
  This path requires `C < 64`, so the stop bit always fits.
- AVX2 flips the sign bit of both operands. Signed comparison then gives
  unsigned order. For key `i` let `b = 8 * floor(i / 8)`, `a = min(b, C - 8)`
  and `l = i - a`. The packed bit is `b + 2 * (l mod 4) + floor(l / 4)`.
  This mapping is injective. The live mask selects just these bits for
  `i < u`, excluding replicated lanes from the last block. Counting the
  selected less-than bits gives `r`.
- NEON subtracts all-ones comparison lanes to add one per smaller key.
  The disjoint vector groups and scalar tail partition the live prefix.
- For split prices, `K[i] = high[i] * 2^64 + low[i]`. The high column is
  sorted. Equal high endpoints imply a uniform high word and a sorted low
  column. Otherwise the first qualifying high word excludes every smaller
  high word. Only its equal-high run can require further comparisons.
- For `0 <= first <= last < C`, the mask `2^last - 2^first` selects exactly
  `[first, last)`. Insertion copies each selected pair of key and slot
  from `i` to `i+1` in descending block order. Erasure copies from `i+1` to
  `i` in ascending block order. This preserves unread sources and writes
  only the destination range. Splits, merges and rotations must preserve
  the same sequence of pairs, including both words of each split price.

### Price index pool

Let `R` bound the number of trees sharing one node pool. A tree-only book uses one tree
per side, so `R = 2`. A hybrid book splits each side's sparse prices into ranges below
and above the dense interval, so `R = 4`. In either case, the trees together hold at
most `N` distinct live price levels.

### B+ tree

Leaves store all price levels. An internal entry stores a child's maximum key and node
index. A node holds at most `2m` entries, and each non-root node holds at least `m`.
Let `L` count leaves, `I` count internal nodes, and `t <= R` count nonempty trees.

Allowing one root per tree gives `L <= N/m + t`. At most `t` internal nodes are roots.
Every other internal node has at least `m` children. Counting edges gives
`m * (I - t) <= L + I - t`, hence `I <= L/(m - 1) + t`. Combining the bounds and using
`m >= 2` yields `L + I <= N/(m - 1) + 3R`. The implementation reserves two additional
temporary nodes for a root split.

Insertion splits full nodes on descent. Deletion borrows from a sibling or merges nodes
on the way back up. A root with only one child contracts to that child.

### B-tree

Every level of the tree can hold actual price entries. An internal node with `k` keys has
`k + 1` children. Each separator strictly divides the key ranges of its two neighboring
children. Each price occurs exactly once. A non-root node holds at least `m` keys and at
most `2m + 1`. The node count is therefore at most `floor(N/m) + R`. The implementation
again reserves two temporary nodes for a root split.

A split promotes the median key together with its price level slot. Deleting an internal
key replaces it with the maximum key and corresponding slot from the left subtree.
Borrowing and merging transfer entries through the parent separator. The minimum and
maximum prices reside in the outermost leaves.

### Removing the best price

Let `p` be the cached extremum for a side. Only when the last order at `p` leaves
may the implementation replace key deletion and a fresh search by `pop_best`.
The required result is the extremum of the previous price set with `p` removed,
or the empty sentinel. Deleting any other level leaves the cached extremum valid.

For a tree, the extremal key is on the path taking only first or only last children.
The same occupancy repairs and root contraction apply as for a key lookup. A B-tree
can remove either leaf extremum directly if the leaf stays sufficiently full.
A B+ tree can do so for the minimum because its separators store child maxima.
Deleting the maximum requires updating the affected ancestor maxima.

For a dense price, clearing its bit can empty a word. Clear each parent bit exactly
when its child word becomes empty. In a fixed window, the first nonempty word encountered contains
the successor or a branch leading to it. All its bits cover a consecutive interval
that contained the old extremum, so every remaining price outside the interval
is less competitive. If all words on the path become empty, the next price can
only be in the lower sparse range for bids or the upper sparse range for asks.

### Sliding price windows

The window is part of the storage policy. Moving it preserves `S`, both best prices,
all level IDs and every FIFO link. The routing interval is always the **current**
interval. A pending target has no effect on eligibility or price priority.

For a circular window, the physical start splits the bitmap into two ranges.
Visit asks in ascending order from the start and wrap once. Visit bids in the
reverse order. On deleting a known best, continue in that direction from the
cleared bit. Once all dense bits on that side are gone, use the same sparse
fallback as in the fixed case.

The owner may take one manual step between commands. In adaptive mode each
successful command updates the tracker once, after all trades and any residual
placement, before a ready result callback. A rejected command leaves the clock
and target untouched. A crossing step removes the incoming sparse entry first,
clears the outgoing cell before reusing it, and moves at most one level each way.
The [window rules](sliding-window.md) specify the sampling and stopping conditions.

### Equivalence of index configurations

Both trees handle full nodes on descent, so looking up an existing price during insertion
can change the tree shape. After each split, the non-root nodes immediately meet the
minimum occupancy bound. Temporary space therefore stays bounded independently of tree
height.

For the same abstract state, a B+ tree leaf scan and an in-order B-tree traversal must
yield the same price sequence. The hybrid index combines the sparse ranges and the
occupied bitmap positions in price order. The Lean theorem
[`cross_policy_restart`](../lean/Mazesoba/Storage/History.lean) relates the index
models through the same `step` and logical snapshot. Both runs produce the same
suffix events and final observations. Capacity rejection depends only on the logical
state, so the snapshot can omit the physical allocation order.

## Snapshots and recovery

The canonical sequence lists bids first, then asks, with best prices first on each side
and FIFO order at each price. A logical snapshot also records the version, precisions,
integer widths, capacity `N`, and order count.

Recovery requires an empty target, a compatible header, a matching entry count, canonical
ordering, and all state invariants. The snapshot defines the FIFO order within a price
level. Logical validation alone cannot detect external reordering within that level.
An invalid snapshot leaves the target unchanged, including its window and sampling
state. Restore builds at the destination's current lower bound with tracking paused.
Success clears any sampling history. A recovered book can follow a different
window trajectory while preserving every logical observation.

The application atomically saves the snapshot and log position at the same command
boundary. After recovery it replays only later committed commands. Given
`restore(capture(S)) = S` and deterministic `step`, induction on any command suffix
yields identical states and outputs at each step. Use a discard sink during replay to
avoid publishing trades twice.

The [first Lean milestone](lean-verification.md) proves the matching, recovery and
bounded-integer rules for the executable models. The [storage proofs](lean-storage-verification.md)
connect those rules to the modeled pools, index algorithms, streaming loop and
SIMD operations. Differential tests check the shipped C++ against these models.
