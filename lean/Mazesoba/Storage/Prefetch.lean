import Mazesoba.Storage.Schedule
import Mazesoba.Storage.Observe

/-! Resolve each hint in the state immediately before the current command.
Addresses are array indices tagged with their pool. No address is an input
to the matching logic or to a later hint. -/

namespace Mazesoba.Storage

variable {p : Policy} {cfg : Config} {s : Book} {b : Impl p cfg.priceWidth}

def prefetch (p : IdPolicy) (n hash : Nat) :=
  hash &&& (p.groups n - 1)

theorem prefetch_safe (p : IdPolicy) (n hash : Nat) :
    prefetch p n hash = hash % p.groups n ∧ prefetch p n hash < p.groups n := by
  obtain ⟨k, eq⟩ := p.pow n
  rw [prefetch, eq, Nat.and_two_pow_sub_one_eq_mod]
  exact ⟨rfl, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

/-- Even a fingerprint collision selects a live order. The bound is the
physical slot budget, which can exceed the logical capacity. -/
theorem candidate_safe (r : Rep cfg b s) {t : Target} {m : Maker}
    {g hash count i : Nat}
    (hit : (Id.hitMask t m cfg.capacity b.ids g hash count).testBit i = true) :
    ∃ cell ∈ b.ids, Id.byAddr b.ids ⟨g,i⟩ = some cell ∧
      b.orders.live cell.slot ∧ cell.slot < p.storage.slots cfg.capacity ∧ cell.slot < sentinel := by
  obtain ⟨cell, mem, _, atLane⟩ := (Id.active_lane hit).2
  obtain ⟨d, x, live, eq⟩ := r.from_cell mem
  refine ⟨cell, mem, atLane, ?_⟩
  rw [Id.Cell.slot, eq]
  exact r.no_dangling live

private theorem edge_live {slots : List Nat} {x y : Nat}
    (edge : Chain.edge slots (some x) = some y) : y ∈ slots :=
  (List.dropWhile_sublist _).subset (List.mem_of_mem_tail (List.mem_of_mem_head? edge))

/-- Resolve the level and both neighbours in the same state as the candidate.
A missing link does not designate an order slot. -/
theorem links_safe (r : Rep cfg b s) {d : Side} {x : Item} (live : x ∈ (b.lane d).items) :
    ∃ row ∈ (b.lane d).index.rows, row.key = x.key ∧
      Rows.find x.key (b.lane d).index.rows = some row ∧
      b.levels.live row.slot ∧ row.slot < cfg.capacity ∧ row.slot < sentinel ∧
      let q := (b.lane d).links.get row.slot
      ∀ y, q.prev.read (some x.slot) = some y ∨ q.next.read (some x.slot) = some y →
        b.orders.live y ∧ y < p.storage.slots cfg.capacity ∧ y < sentinel := by
  obtain ⟨row, mem, key⟩ := (r.lane d).level_of_item live
  obtain ⟨active, bound, small⟩ := r.level_safe mem
  have found := (Rows.find_key_iff (r.lane d).index.sorted).mpr ⟨mem, key⟩
  refine ⟨row, mem, key, found, active, bound, small, ?_⟩
  have linked := (r.lane d).linked row mem
  have inQueue : x ∈ (b.lane d).queue row.key := List.mem_filter.mpr ⟨live, by simp [key]⟩
  have src : Fifo.Source (((b.lane d).queue row.key).map Item.slot) (some x.slot) :=
    List.mem_map_of_mem inQueue
  dsimp only
  intro y link
  have member : y ∈ ((b.lane d).queue row.key).map Item.slot := by
    rcases link with prev | next
    · rw [linked.backward _ src] at prev
      exact List.mem_reverse.mp (edge_live prev)
    · rw [linked.forward _ src] at next
      exact edge_live next
  obtain ⟨item, present, rfl⟩ := List.mem_map.mp member
  exact r.no_dangling (d := d) (List.mem_filter.mp present).1

inductive Address where
  | group (index : Nat)
  | order (slot : Nat)
  | level (slot : Nat)
  deriving DecidableEq, Repr

def Address.Safe (cfg : Config) (b : Impl p cfg.priceWidth) : Address → Prop
  | .group g => g < p.ids.groups cfg.capacity
  | .order slot =>
    b.orders.live slot ∧ slot < p.storage.slots cfg.capacity ∧ slot < sentinel
  | .level slot => b.levels.live slot ∧ slot < cfg.capacity ∧ slot < sentinel

/-- Only the first matching lane of the home group is examined. No overflow
probe or full ID comparison is needed to hint the order itself. -/
def homeCandidate (cfg : Config) (b : Impl p cfg.priceWidth) (hash : Nat) : Option Nat :=
  match p.ids with
  | .linear => none
  | .grouped m =>
    let g := prefetch p.ids cfg.capacity hash
    let mask := Id.hitMask p.search m cfg.capacity b.ids g hash (b.fields.count g)
    (Id.firstLane mask).bind fun i => (Id.byAddr b.ids ⟨g,i⟩).map Id.Cell.slot

private theorem first_fingerprint (t : Target) (bytes : Nat → Nat) (fp : Nat) :
    Id.firstLane (Id.tagMask t bytes fp) = (List.range 12).find? (fun i => bytes i == fp) := by
  have scan (is : List Nat) (inside : ∀ i ∈ is, i < 12) :
      is.find? (Id.tagMask t bytes fp).testBit =
        is.find? (fun i => bytes i == fp) := by
    induction is with
    | nil => rfl
    | cons i rest ih =>
      have yes : (Id.tagMask t bytes fp).testBit i = (bytes i == fp) :=
        Bool.eq_iff_iff.mpr (by simp [Id.tagMask_iff, inside i List.mem_cons_self])
      rw [List.find?_cons, List.find?_cons, yes, ih (fun j hj => inside j (List.mem_cons_of_mem _ hj))]
  exact (Id.first_lane t bytes fp).trans (scan _ (fun i hi => List.mem_range.mp hi))

/-- The home probe agrees with an increasing scan of just the twelve
payload bytes against the undisplaced fingerprint. -/
theorem homeCandidate_first {m : Maker} (grouped : p.ids = .grouped m)
    (cfg : Config) (b : Impl p cfg.priceWidth) (hash : Nat) :
    let g := prefetch p.ids cfg.capacity hash
    let bytes := Id.bytes m cfg.capacity b.ids g (b.fields.count g)
    let fp := Id.fingerprint (hash % 2^32)
    homeCandidate cfg b hash =
      ((List.range 12).find? (fun i => bytes i == fp)).bind
        fun i => (Id.byAddr b.ids ⟨g,i⟩).map Id.Cell.slot := by
  intro g bytes fp
  have home : hash % (IdPolicy.grouped m).groups cfg.capacity = g := by
    rw [← grouped]
    exact (prefetch_safe ..).1.symm
  have tag : Id.tag (.grouped m) cfg.capacity hash g = fp := by
    rw [Id.tag, if_pos home, Nat.add_zero]
  unfold homeCandidate
  split
  next h => rw [grouped] at h; contradiction
  next maker h =>
    have eq : maker = m := IdPolicy.grouped.inj (h.symm.trans grouped)
    subst maker
    have first : Id.firstLane (Id.hitMask p.search m cfg.capacity b.ids g hash (b.fields.count g)) =
        (List.range 12).find? (fun i => bytes i == fp) := by
      unfold Id.hitMask
      rw [tag]
      exact first_fingerprint _ _ _
    exact congrArg (fun lane : Option Nat =>
      lane.bind fun i => (Id.byAddr b.ids ⟨g,i⟩).map Id.Cell.slot) first

theorem homeCandidate_safe (r : Rep cfg b s) {hash slot : Nat}
    (found : homeCandidate cfg b hash = some slot) :
    Address.Safe cfg b (.order slot) ∧
      ∃ d x, x ∈ (b.lane d).items ∧ x.slot = slot ∧ b.readSlot slot = some (d,x) := by
  unfold homeCandidate at found
  split at found
  · contradiction
  next m _ =>
    let g := prefetch p.ids cfg.capacity hash
    let mask := Id.hitMask p.search m cfg.capacity b.ids g hash (b.fields.count g)
    obtain ⟨i, first, hitSlot⟩ := Option.bind_eq_some.mp found
    have scan : Id.firstLane mask = (List.range 12).find? mask.testBit :=
      Id.first_lane p.search (Id.bytes m cfg.capacity b.ids g (b.fields.count g))
        (Id.tag (.grouped m) cfg.capacity hash g)
    have hit : mask.testBit i = true := List.find?_some (scan.symm.trans first)
    obtain ⟨cell, mem, lane, safe⟩ := candidate_safe r hit
    change (Id.byAddr b.ids ⟨g,i⟩).map Id.Cell.slot = some slot at hitSlot
    rw [lane] at hitSlot
    have slotEq : cell.slot = slot := Option.some.inj hitSlot
    subst slot
    obtain ⟨d, x, live, eq⟩ := r.from_cell mem
    have same : cell.slot = x.slot := congrArg Binding.slot eq
    exact ⟨safe, d, x, live, same.symm, by rw [same, read_slot r live]⟩

def linkTargets (level : Nat) (prev next : Option Nat) : List Address :=
  (prev.toList ++ next.toList).map Address.order ++
    if prev.isNone || next.isNone then [.level level] else []

theorem level_iff (level y : Nat) (prev next : Option Nat) :
    Address.level y ∈ linkTargets level prev next ↔
      y = level ∧ (prev = none ∨ next = none) := by
  cases prev <;> cases next <;> simp [linkTargets]

theorem neighbor_iff (level y : Nat) (prev next : Option Nat) :
    Address.order y ∈ linkTargets level prev next ↔ prev = some y ∨ next = some y := by
  cases prev <;> cases next <;> simp [linkTargets, eq_comm]

/-- An item's level field is represented by the row of its side and price.
Only a full ID match permits reading the corresponding FIFO. -/
def resolveLinks {w : Width} (b : Impl p w) (slot id : Nat) : List Address :=
  match b.readSlot slot with
  | none => []
  | some (d, x) =>
    if x.order.id != id then [] else
    let lane := b.lane d
    match Rows.find x.key lane.index.rows with
    | none => []
    | some row =>
      let q := lane.links.get row.slot
      linkTargets row.slot (q.prev.read (some slot)) (q.next.read (some slot))

def resolveHint (cfg : Config) (b : Impl p cfg.priceWidth) : Hint → List Address
  | .group hash => [.group (prefetch p.ids cfg.capacity hash)]
  | .order hash => (homeCandidate cfg b hash).toList.map Address.order
  | .links id hash =>
    match homeCandidate cfg b hash with
    | none => []
    | some slot => resolveLinks b slot id

theorem order_target {hash slot : Nat} (hit : homeCandidate cfg b hash = some slot) :
    resolveHint cfg b (.order hash) = [.order slot] := by
  rw [resolveHint, hit]; rfl

theorem matched_links {hash slot : Nat} {d : Side} {x : Item} {row : Row}
    (hit : homeCandidate cfg b hash = some slot) (read : b.readSlot slot = some (d,x))
    (found : Rows.find x.key (b.lane d).index.rows = some row) :
    let q := (b.lane d).links.get row.slot
    resolveHint cfg b (.links x.order.id hash) =
      linkTargets row.slot (q.prev.read (some slot)) (q.next.read (some slot)) := by
  simp [resolveHint, hit, resolveLinks, read, found]

theorem mismatch_skips_links {hash slot id : Nat} {d : Side} {x : Item}
    (hit : homeCandidate cfg b hash = some slot) (read : b.readSlot slot = some (d,x))
    (mismatch : x.order.id ≠ id) : resolveHint cfg b (.links id hash) = [] := by
  simp [resolveHint, hit, resolveLinks, read, mismatch]

theorem resolveHint_safe (r : Rep cfg b s) (op : Hint) :
    ∀ a ∈ resolveHint cfg b op, Address.Safe cfg b a := by
  intro a mem
  cases op with
  | group h =>
    obtain rfl := List.mem_singleton.mp mem
    exact (prefetch_safe ..).2
  | order h =>
    simp only [resolveHint, List.mem_map, Option.mem_toList] at mem
    obtain ⟨slot, hit, rfl⟩ := mem
    exact (homeCandidate_safe r hit).1
  | links id h =>
    rw [resolveHint] at mem
    cases hit : homeCandidate cfg b h with
    | none => simp [hit] at mem
    | some slot =>
      obtain ⟨_, d, x, live, same, read⟩ := homeCandidate_safe r hit
      obtain ⟨row, _, _, found, active, bound, small, links⟩ := links_safe r live
      simp only [hit, resolveLinks, read] at mem
      split at mem
      · contradiction
      rw [found] at mem
      subst slot
      cases a with
      | group g =>
        simp only [linkTargets, List.mem_append, List.mem_map] at mem
        split at mem <;> simp at mem
      | order y => exact links y ((neighbor_iff ..).mp mem)
      | level y =>
        have eq := ((level_iff ..).mp mem).1
        subst y
        exact ⟨active, bound, small⟩

end Mazesoba.Storage
