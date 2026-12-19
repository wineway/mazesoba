import Mazesoba.Storage.Rep

namespace Mazesoba.Storage

variable {p : Policy} {w : Width} {cfg : Config} {b : Impl p cfg.priceWidth}
  {s : Book} {xs : List Order} {d : Side} {a : Lane p w}

theorem mapM_checked {α β : Type} {xs : List α} {fn : α → Option β} {out : α → β}
    (ok : ∀ x ∈ xs, fn x = some (out x)) : xs.mapM fn = some (xs.map out) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons, ok a (by simp), ih (fun x hx => ok x (by simp [hx]))]
    rfl

theorem before_ahead (d : Side) (x y : Price) :
    before d x y = true ↔ ahead d x.val y.val := by cases d <;> simp [before, ahead]

theorem ahead_eq {x y : Nat} (a : ahead d x y) (b : ahead d y x) : x = y := by
  cases d <;> simp [ahead] at * <;> omega

private theorem front_partition (key : Nat) (items : List Item)
    (best : ∀ x ∈ items, ahead d key x.key)
    (ord : items.Pairwise (fun a b => ahead d a.key b.key)) :
    items.filter (fun a => a.key == key) ++ items.filter (fun a => a.key != key) = items := by
  induction items with
  | nil => rfl
  | cons a items ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp ord
    by_cases same : a.key = key
    · have rec := ih (fun x hx => best x (by simp [hx])) tail
      simp [same, rec]
    · have absent : ∀ x ∈ items, x.key ≠ key := by
        intro x hx eq
        have reverse := first x hx
        rw [eq] at reverse
        exact same (ahead_eq reverse (best a (by simp)))
      have all := List.filter_eq_self.mpr (show ∀ x ∈ items, (x.key != key) = true from
        fun x hx => bne_iff_ne.mpr (absent x hx))
      have none := List.filter_eq_nil_iff.mpr (show ∀ x ∈ items, ¬ (x.key == key) = true from
        fun x hx => by simp [absent x hx])
      simp [same, all, none]

private theorem concatenate (items : List Item) (rows : Rows)
    (covered : ∀ k, k ∈ Rows.keys rows ↔ k ∈ items.map Item.key)
    (strict : rows.Pairwise (fun a b => ahead d a.key b.key ∧ a.key ≠ b.key))
    (ord : items.Pairwise (fun a b => ahead d a.key b.key)) :
    rows.flatMap (fun r => items.filter (fun a => a.key == r.key)) = items := by
  induction rows generalizing items with
  | nil =>
    cases items with
    | nil => rfl
    | cons x xs => have := (covered x.key).mpr (by simp); contradiction
  | cons r rs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp strict
    have best : ∀ x ∈ items, ahead d r.key x.key := by
      intro x hx
      obtain ⟨y, hy, eq⟩ := List.mem_map.mp ((covered x.key).mpr (List.mem_map_of_mem hx))
      rw [← eq]
      rcases List.mem_cons.mp hy with rfl | more
      · simp [ahead]
      exact (head _ more).1
    let rest := items.filter (fun a => a.key != r.key)
    have hits : ∀ k, k ∈ Rows.keys rs ↔ k ∈ rest.map Item.key := by
      intro k
      constructor
      · intro live
        obtain ⟨y, hy, eq⟩ := List.mem_map.mp live
        obtain ⟨z, hz, zk⟩ := List.mem_map.mp ((covered k).mp (List.mem_cons_of_mem _ live))
        exact List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨hz, bne_iff_ne.mpr
          (fun he => (head y hy).2 (he.symm.trans (zk.trans eq.symm)))⟩, zk⟩
      · intro mem
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp mem
        obtain ⟨old, diff⟩ := List.mem_filter.mp hz
        exact (List.mem_cons.mp ((covered _).mpr (List.mem_map_of_mem old))).resolve_left
          (bne_iff_ne.mp diff)
    have rec := ih rest hits tail (ord.sublist List.filter_sublist)
    have filters : rs.map (fun y => rest.filter (fun a => a.key == y.key)) =
        rs.map (fun y => items.filter (fun a => a.key == y.key)) := by
      apply List.map_congr_left
      intro y hy
      unfold rest
      rw [List.filter_filter]
      apply List.filter_congr
      intro x _
      have diff := (head _ hy).2
      apply Bool.eq_iff_iff.mpr
      simp
      intro eq
      exact fun bad => diff (bad.symm.trans eq)
    rw [List.flatMap_def, filters] at rec
    rw [List.flatMap_cons, List.flatMap_def, rec]
    exact front_partition _ _ best ord

theorem View.queues (v : View d a xs) (order : Sorted d xs) :
    (Rows.visit d a.index.rows).flatMap (fun r => a.queue r.key) = a.items := by
  have covered : ∀ k, k ∈ Rows.keys (Rows.visit d a.index.rows) ↔ k ∈ a.items.map Item.key := by
    intro k
    rw [← v.key_set]
    simp only [Rows.keys, List.mem_map, Rows.visit_mem]
  apply concatenate _ _ covered (Rows.visit_strict v.index.sorted d)
  rw [← v.decoded] at order
  apply (List.pairwise_map.mp order).imp
  intro x y le
  exact (before_ahead ..).mp le

def fetchItem (items : List Item) (slot : Nat) := items.find? (fun x => x.slot == slot)

def Impl.readQueue (b : Impl p w) (d : Side) (r : Row) : Option (List Item) :=
  let a := b.lane d
  let slots := (a.queue r.key).map Item.slot
  let links := (a.links.get r.slot).next
  if b.levels.live r.slot then
    (links.walk slots slots.length links.start).bind
      (fun path => path.mapM (fetchItem a.items))
  else none

def Impl.visitSide (b : Impl p w) (d : Side) : Option (List Order) := do
  let levels ← (b.lane d).index.visit d
  let runs ← levels.mapM (b.readQueue d)
  return runs.flatten.map Item.order

theorem read_queue (r : Rep cfg b s) {row : Row} (mem : row ∈ (b.lane d).index.rows) :
    b.readQueue d row = some ((b.lane d).queue row.key) := by
  have walk := (Fifo.traverse ((r.lane d).linked row mem) (r.queue_unique d row.key)).1
  simp only [Impl.readQueue, (r.level_safe mem).1, if_true, walk]
  apply map_fetch (key := Item.slot)
  exact fun x hx => find_key (r.lane_slots d) (List.mem_filter.mp hx).1

theorem visit_side (r : Rep cfg b s) (d : Side) : b.visitSide d = some (s.side d) := by
  have v := r.lane d
  have walk := mapM_checked (xs := Rows.visit d (b.lane d).index.rows) (fn := b.readQueue d)
    (out := fun row => (b.lane d).queue row.key) (fun row mem => read_queue r (Rows.visit_mem.mp mem))
  rw [Impl.visitSide, Index.visit_ok v.index r.fit]
  change (do
    let runs ← (Rows.visit d (b.lane d).index.rows).mapM (b.readQueue d)
    pure (runs.flatten.map Item.order)) = _
  rw [walk]
  have same := v.queues (r.wf.sides d).ownSorted
  rw [List.flatMap_def] at same
  exact congrArg some ((congrArg (List.map Item.order) same).trans v.decoded)

end Mazesoba.Storage
