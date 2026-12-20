import Mazesoba.Storage.WindowCells
import Mazesoba.Storage.WindowTrees
import Mazesoba.Storage.Tracking

/-! Combine the four sparse trees, two bitmap images and one shared level-ID
array. Decode their actual post-edit walks through the level and order pools
of the completed command. The command interpreter can keep its own index. -/

namespace Mazesoba.Storage.Sliding

structure Bands (p : Policy) (w : Width) where
  low : Sparse p w
  high : Sparse p w
  bits : Bitmap.Image

structure Store (p : Policy) (w : Width) where
  slots : Cells
  bid : Bands p w
  ask : Bands p w

variable {p : Policy} {w : Width} {cfg : Config} {s : Book} {b : Impl p cfg.priceWidth}
  {a : Locations} {f g : Frame} {i : Store p cfg.priceWidth} {d : Side} {x : Row}

def Store.lane (i : Store p w) (d : Side) := if d = .buy then i.bid else i.ask

def Store.trees (i : Store p w) := [i.bid.low, i.bid.high, i.ask.low, i.ask.high]

def levelId (book : Impl p w) (k : Nat) :=
  ((Rows.find k (book.rows .buy)).map Row.slot).getD sentinel

def fetchLevel (book : Impl p w) (slot : Nat) :=
  (book.rows .buy).find? (fun r => r.slot == slot)

theorem rows_sub (book : Impl p w) (d : Side) :
    (book.lane d).index.rows.Sublist (book.rows .buy) := by
  cases d
  · exact List.sublist_append_left ..
  · exact List.sublist_append_right ..

theorem level_id (r : Rep cfg b s) (mem : x ∈ (b.lane d).index.rows) :
    levelId b x.key = x.slot := by
  rw [levelId, (Rows.find_key_iff (joint_sorted r)).mpr ⟨(rows_sub b d).subset mem, rfl⟩]
  rfl

structure Bands.OK (z : Bands p w) (f : Frame) (a : Locations) (rows : Rows) : Prop where
  low : z.low.OK
  high : z.high.OK
  below : z.low.rows = part a .low rows
  above : z.high.rows = part a .high rows
  mask : Mask f (resident f (Rows.keys rows)) z.bits

structure Store.OK (i : Store p w) (book : Impl p w) (f : Frame) (a : Locations) : Prop where
  aligned : Aligned f a (liveKeys book)
  array : Stored (levelId book) f (resident f (liveKeys book)) i.slots
  band : ∀ d, (i.lane d).OK f a (book.lane d).index.rows

def Bands.edit (z : Bands p w) (f g : Frame) (rows : Rows) : Option (Bands p w) := do
  let below ← editTree z.low f g rows true
  let above ← editTree z.high f g rows false
  let reset := changeMask false f (crossings false f g (Rows.keys rows)) z.bits
  let bits := changeMask true g (crossings true f g (Rows.keys rows)) reset
  return ⟨below, above, bits⟩

def Store.edit (i : Store p w) (book : Impl p w) (f g : Frame) : Option (Store p w) := do
  let clear := clearSlot f (crossings false f g (liveKeys book)) i.slots
  let slots := writeSlot (levelId book) g (crossings true f g (liveKeys book)) clear
  let bid ← i.bid.edit f g book.bid.index.rows
  let ask ← i.ask.edit f g book.ask.index.rows
  return ⟨slots, bid, ask⟩

theorem edit_bands (r : Rep cfg b s) (ok : i.OK b f a) (cut : f.head < f.width)
    (goal : Nat) (d : Side) :
    let g := step f goal (liveKeys b)
    let rows := (b.lane d).index.rows
    ∃ z, (i.lane d).edit f g rows = some z ∧ z.OK g (relocate f g a) rows := by
  have side := (r.lane d).index
  have old := ok.band d
  obtain ⟨lo, first, below, left⟩ := edit_tree cut ok.aligned side.sorted side.bound
    (all_live b d) true old.low old.below goal
  obtain ⟨hi, last, above, right⟩ := edit_tree cut ok.aligned side.sorted side.bound
    (all_live b d) false old.high old.above goal
  have marks := edit_mask cut (unique_keys r) ((rows_sub b d).map Row.key) goal old.mask
  refine ⟨⟨lo, hi, _⟩, ?_, below, above, left, right, marks⟩
  simp [Bands.edit, first, last]
  rfl

theorem edit_store (r : Rep cfg b s) (ok : i.OK b f a) (cut : f.head < f.width)
    (goal : Nat) :
    let g := step f goal (liveKeys b)
    ∃ out, i.edit b f g = some out ∧ out.OK b g (relocate f g a) := by
  obtain ⟨bid, left, one⟩ := edit_bands r ok cut goal .buy
  obtain ⟨ask, right, two⟩ := edit_bands r ok cut goal .sell
  have slots := edit_cells cut (unique_keys r) goal ok.array
  refine ⟨⟨_, bid, ask⟩, ?_, relocate_ok cut ok.aligned goal, slots, ?_⟩
  · simp only [Store.lane, Impl.lane, if_true, reduceCtorEq, if_false] at left right
    simp [Store.edit, left, right]
    rfl
  intro d
  cases d
  · exact one
  · exact two

/-- Read the stored B+ leaf chain or B-tree walk on each side of the
bitmap traversal. Only a level ID is needed to recover the row. -/
def Store.readRows (i : Store p w) (book : Impl p w) (f : Frame) (d : Side) : Option Rows := do
  let z := i.lane d
  let lo ← z.low.visit d
  let mid ← visitCells f i.slots z.bits d
  let hi ← z.high.visit d
  let ids := if d = .buy then hi.map Row.slot ++ mid ++ lo.map Row.slot
    else lo.map Row.slot ++ mid ++ hi.map Row.slot
  ids.mapM (fetchLevel book)

def Store.orders (i : Store p w) (book : Impl p w) (f : Frame) (d : Side) :
    Option (List Order) := do
  let levels ← i.readRows book f d
  let runs ← levels.mapM (book.readQueue d)
  return runs.flatten.map Item.order

theorem read_store (r : Rep cfg b s) (ok : i.OK b f a) (cut : f.head < f.width)
    (fit : f.width ≤ sentinel) (d : Side) :
    i.readRows b f d = some (Rows.visit d (b.lane d).index.rows) := by
  have side := (r.lane d).index
  have valid := ok.band d
  have mid := visit_cells cut fit side.sorted side.bound ok.aligned (all_live b d)
    (fun _ hx => level_id r hx) ok.array valid.mask d
  have lookup : ((Rows.visit d (b.lane d).index.rows).map Row.slot).mapM (fetchLevel b) =
      some (Rows.visit d (b.lane d).index.rows) :=
    map_fetch (fun _ hx => find_key (r.levels .buy).unique
      ((rows_sub b d).subset (Rows.visit_mem.mp hx)))
  rw [← lookup]
  simp only [Store.readRows, Sparse.visit_ok valid.low, Sparse.visit_ok valid.high, mid,
    valid.below, valid.above, Option.bind_eq_bind, Option.bind_some]
  conv => rhs; rw [← parts ok.aligned (all_live b d) side.sorted]
  cases d <;> simp [Rows.visit]

theorem store_refines (r : Rep cfg b s) (ok : i.OK b f a) (cut : f.head < f.width)
    (fit : f.width ≤ sentinel) (d : Side) :
    (i.readRows b f d).bind List.head? = (b.lane d).cache ∧ i.orders b f d = some (s.side d) := by
  have v := r.lane d
  have source := visit_side r d
  rw [Impl.visitSide, Index.visit_ok v.index r.fit] at source
  rw [Store.orders, read_store r ok cut fit d, v.cache, Rows.top_visit]
  exact ⟨rfl, source⟩


private theorem part_count {rows : Rows} (ok : Aligned f a (Rows.keys rows)) :
    (part a .low rows).length + (part a .high rows).length =
      sparseCount f (Rows.keys rows) := by
  induction rows with
  | nil => rfl
  | cons x rows ih =>
    have head := ok x.key (List.mem_map_of_mem List.mem_cons_self)
    have tail := ih (fun _ hk => ok _ (List.mem_cons_of_mem _ hk))
    unfold part sparseCount Rows.keys at tail ⊢
    simp only [List.map_cons, List.filter_cons, head, Frame.route, covered]
    split <;> repeat' split
    all_goals simp [Place.zone, covered] at * <;> omega

theorem store_entries (ok : i.OK b f a) :
    Arena.entries i.trees = sparseCount f (liveKeys b) := by
  have below := ok.band .buy
  have above := ok.band .sell
  simp only [Store.lane, Impl.lane, if_true, reduceCtorEq, if_false] at below above
  rw [liveKeys, ← part_count ok.aligned]
  simp [Store.trees, Arena.entries, below.below, below.above, above.below, above.above,
    Impl.rows, Impl.lane, Side.flip, part]
  omega

theorem store_budget (r : Rep cfg b s) (hybrid : p.hybrid = true) (ok : i.OK b g a)
    (before : Frame) :
    Arena.used i.trees + 2 ≤ p.capacity cfg.priceWidth cfg.capacity ∧
      Arena.entries i.trees =
        sparseCount before (liveKeys b) - (crossings true before g (liveKeys b)).length +
        (crossings false before g (liveKeys b)).length := by
  have count : (liveKeys b).length ≤ cfg.capacity := by
    rw [liveKeys, Rows.keys, List.length_map]
    exact Nat.le_trans (r.levels_le .buy) r.wf.capacity
  have exactCount := (store_entries ok).trans (entry_balance before g (liveKeys b)).2.symm
  refine ⟨pool_budget ?_ (by simp [Store.trees, Policy.trees, hybrid]) count exactCount, exactCount⟩
  intro z hz
  simp only [Store.trees, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact (ok.band .buy).low
  · exact (ok.band .buy).high
  · exact (ok.band .sell).low
  · exact (ok.band .sell).high

/-- Run one actual edit of the modelled index. The postcondition is
reusable as the next precondition if the set of levels stays unchanged. -/
theorem step_refines (r : Rep cfg b s) (hybrid : p.hybrid = true) (ok : i.OK b f a)
    (cut : f.head < f.width) (fit : f.width ≤ sentinel) (goal : Nat) :
    let g := step f goal (liveKeys b)
    ∃ out, i.edit b f g = some out ∧ out.OK b g (relocate f g a) ∧
      Arena.used out.trees + 2 ≤ p.capacity cfg.priceWidth cfg.capacity ∧
      (∀ side, (out.readRows b g side).bind List.head? = (b.lane side).cache ∧
        out.orders b g side = some (s.side side)) := by
  obtain ⟨out, change, valid⟩ := edit_store r ok cut goal
  refine ⟨out, change, valid, (store_budget r hybrid valid f).1, ?_⟩
  by_cases same : goal = f.start
  · simp only [step, same, or_true, if_true] at valid ⊢
    exact store_refines r valid cut fit
  obtain ⟨positive, width, _⟩ := progress cut same (liveKeys b)
  exact store_refines r valid positive (by rw [width]; exact fit)

theorem adaptive_store_refines (r : Rep cfg b s) (hybrid : p.hybrid = true)
    (ok : i.OK b f a) (fit : f.width ≤ sentinel) (settings : Settings) (maxKey : Nat)
    (control : Control) (success : Bool) (quote : Option (Nat × Nat)) (cut : f.head < f.width) :
    let g := (maintain settings maxKey f control success quote (liveKeys b)).1
    ∃ out, i.edit b f g = some out ∧ out.OK b g (relocate f g a) ∧
      Arena.used out.trees + 2 ≤ p.capacity cfg.priceWidth cfg.capacity ∧
      (∀ side, (out.readRows b g side).bind List.head? = (b.lane side).cache ∧
        out.orders b g side = some (s.side side)) := by
  rcases one_step settings maxKey f control success quote (liveKeys b) with same | ⟨_, t, _, eq⟩
  · rw [same]
    simpa only [step, or_true, if_true] using step_refines r hybrid ok cut fit f.start
  rw [eq]
  exact step_refines r hybrid ok cut fit t


/-- Turn the existing fixed hybrid representation into an initial
window with head zero. Reuse all four trees and both bitmap images. -/
def initial (p : Policy) : Frame := ⟨p.start, p.width, 0⟩

def fixedSlots (book : Impl p w) : Cells := fun slot =>
  if slot < p.width ∧ p.start + slot ∈ liveKeys book then
    some (levelId book (p.start + slot)) else none

def fixedBands (z : Index p w) : Bands p w := ⟨z.low, z.high, z.image⟩

def fixedStore (book : Impl p w) : Store p w :=
  ⟨fixedSlots book, fixedBands book.bid.index, fixedBands book.ask.index⟩

private theorem first_zone (hybrid : p.hybrid = true) (k : Nat) :
    ((initial p).route k).zone = p.zone k := by
  simp only [initial, Frame.route, Policy.zone, hybrid, Bool.not_true, Bool.false_eq_true,
    if_false]
  split <;> repeat' split
  all_goals first | rfl | omega

private theorem first_slot {k : Nat} (live : covered (initial p) k) :
    (initial p).slot k = k - p.start := by
  simp [covered, initial] at live
  simp [Frame.slot, initial, Ring.pos, show k - p.start < p.width by omega]

private theorem fixed_range {z : Index p w} (ok : z.OK) (hybrid : p.hybrid = true)
    (zone : Zone) :
    z.range zone = part (initial p).route zone z.rows := by
  apply ordered_ext (r := fun x y : Row => x.key < y.key) (fun _ _ => Nat.lt_asymm)
    (List.pairwise_map.mp (ok.range_sorted zone)) (List.pairwise_map.mp (part_strict ok.sorted _ _))
  intro x
  simp only [part, List.mem_filter, decide_eq_true_eq, first_zone hybrid]
  constructor
  · intro mem
    refine ⟨Index.range_sub z zone mem, ?_⟩
    cases zone
    · exact ok.below _ mem
    · exact ok.dense.range _ mem
    · exact ok.above _ mem
  rintro ⟨mem, rfl⟩
  exact ok.routed mem

theorem fixed_bands {z : Index p w} (ok : z.OK) (hybrid : p.hybrid = true) :
    (fixedBands z).OK (initial p) (initial p).route z.rows := by
  refine ⟨ok.low, ok.high, fixed_range ok hybrid .low, fixed_range ok hybrid .high, ?_⟩
  have dense (k : Nat) : p.zone k = .dense ↔ covered (initial p) k := by
    simp [dense_iff, covered, initial, hybrid]
    omega
  have marks : Bitmap.marked ((resident (initial p) z.rows.keys).map (initial p).slot) =
      Bitmap.marked (Dense.support p z.cells) := by
    apply Bitmap.same_support
    intro slot
    constructor
    · intro hit
      obtain ⟨k, mem, rfl⟩ := List.mem_map.mp hit
      obtain ⟨live, inside⟩ := List.mem_filter.mp mem
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp live
      have atKey := ok.routed hx
      rw [(dense _).mpr inside] at atKey
      exact List.mem_map.mpr ⟨x, atKey, (first_slot inside).symm⟩
    intro hit
    obtain ⟨x, mem, rfl⟩ := List.mem_map.mp hit
    have yes := (dense _).mp (ok.dense.range x mem)
    exact List.mem_map.mpr ⟨x.key, List.mem_filter.mpr
      ⟨List.mem_map_of_mem (Index.range_sub z .dense mem), yes⟩, first_slot yes⟩
  rw [Mask, marks]
  exact ok.marks

theorem fixed_store (r : Rep cfg b s) (hybrid : p.hybrid = true) :
    (fixedStore b).OK b (initial p) (initial p).route := by
  refine ⟨fun _ _ => rfl, ?_, ?_⟩
  · intro pos slot
    constructor
    · change fixedSlots b pos = some slot → _
      simp only [fixedSlots]
      split
      · next h =>
          intro eq
          have inside : covered (initial p) (p.start + pos) := by
            simp [covered, initial, h.1]
          exact ⟨_, List.mem_filter.mpr ⟨h.2, inside⟩,
            by rw [first_slot inside, Nat.add_sub_cancel_left], Option.some.inj eq⟩
      intro eq
      contradiction
    rintro ⟨k, mem, rfl, rfl⟩
    have ⟨live, inside⟩ := List.mem_filter.mp mem
    rw [first_slot inside]
    simp [covered, initial] at inside
    change fixedSlots b (k - p.start) = some (levelId b k)
    simp [fixedSlots, Nat.add_sub_of_le inside.1, live, show k - p.start < p.width by omega]
  intro side
  cases side
  · exact fixed_bands (r.lane .buy).index hybrid
  · exact fixed_bands (r.lane .sell).index hybrid

end Mazesoba.Storage.Sliding
