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

## Preallocation bounds

At most `N` orders can be live, so there are at most `N` nonempty price levels. The order
and level pools each reserve `N` slots.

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
and the scalar mask must select the same lanes, and every candidate still needs
a full ID comparison.

A lookup checks the current group before it considers stopping. If its counter
is zero, no live key starting at the search origin can occur later on that
probe path. An empty lane alone cannot justify stopping. Remember the first
vacancy and keep probing until absence is established and a vacancy is known.
Search visits at most `G` groups. At least half the lanes are empty, so a miss
always yields a valid insertion location. If matching removes makers before
the incoming residual rests, that vacancy remains free. Incrementing the full
path for the residual restores reachability even if earlier holes opened.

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
when its child word becomes empty. The first nonempty word encountered contains
the successor or a branch leading to it. All its bits cover a consecutive interval
that contained the old extremum, so every remaining price outside the interval
is less competitive. If all words on the path become empty, the next price can
only be in the lower sparse range for bids or the upper sparse range for asks.

### Equivalence of index configurations

Both trees handle full nodes on descent, so looking up an existing price during insertion
can change the tree shape. After each split, the non-root nodes immediately meet the
minimum occupancy bound. Temporary space therefore stays bounded independently of tree
height.

For the same abstract state, a B+ tree leaf scan and an in-order B-tree traversal must
yield the same price sequence. The hybrid index combines the sparse ranges and the
occupied bitmap positions in price order. Proving that each representation implements
`step` would establish equivalence across index configurations for snapshots and command
suffixes. Capacity rejection depends only on the logical state, so the snapshot can omit
the physical allocation order.

## Snapshots and recovery

The canonical sequence lists bids first, then asks, with best prices first on each side
and FIFO order at each price. A logical snapshot also records the version, precisions,
integer widths, capacity `N`, and order count.

Recovery requires an empty target, a compatible header, a matching entry count, canonical
ordering, and all state invariants. The snapshot defines the FIFO order within a price
level. Logical validation alone cannot detect external reordering within that level.
An invalid snapshot leaves the target unchanged.

The application atomically saves the snapshot and log position at the same command
boundary. After recovery it replays only later committed commands. Given
`restore(capture(S)) = S` and deterministic `step`, induction on any command suffix
yields identical states and outputs at each step. Use a discard sink during replay to
avoid publishing trades twice.

This document specifies the model and its proof obligations. The Lean proofs remain
future work.
