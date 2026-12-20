import Mazesoba.Storage.Rest

/-! Removing an arbitrary order can release its level only on the last
unlink. The cached extremum decides between erase and pop. -/

namespace Mazesoba.Storage

variable {p : Policy} {cfg : Config} {b : Impl p cfg.priceWidth} {s : Book} {d : Side}
  {row : Row} {x : Item}

theorem unlink_links (r : Rep cfg b s) (live : x ∈ (b.lane d).items)
    (existing : row ∈ (b.lane d).index.rows) (key : row.key = x.key)
    (y : Row) (mem : y ∈ (b.lane d).index.rows) :
    let lane := b.lane d
    let t := lane.links.unlink row.slot x.slot
    Fifo.OK (t.get y.slot)
      (((lane.items.erase x).filter (fun z => z.key == y.key)).map Item.slot) := by
  dsimp only
  rw [Fifo.Table.unlink, ← List.erase_filter]
  by_cases eq : y = row
  · subst y
    have there : x ∈ (b.lane d).queue row.key := List.mem_filter.mpr ⟨live, by simp [key]⟩
    have unique := r.queue_unique d row.key
    rw [Fifo.Table.get_put]
    change Fifo.OK _ ((((b.lane d).queue row.key).erase x).map Item.slot)
    rw [map_erase unique there]
    exact Fifo.unlink_ok ((r.lane d).linked _ existing) unique (List.mem_map_of_mem there)
  · have unique := (r.levels d).unique
    rw [Impl.rows, List.map_append] at unique
    have diff : y.slot ≠ row.slot :=
      fun same => eq (same_key (List.pairwise_append.mp unique).1 mem existing same)
    have absent : x ∉ (b.lane d).queue y.key := fun hx =>
      eq (same_key (r.lane d).index.sorted.nodup mem existing
        (((eq_of_beq (List.mem_filter.mp hx).2).symm).trans key.symm))
    unfold Lane.queue at absent
    rw [Fifo.Table.other _ _ diff, List.erase_of_not_mem absent]
    exact (r.lane d).linked _ mem

/-- Use the saved neighbours just as the matching engine does. This also
allows the cancellation path to defer side selection until the last order. -/
def hasNeighbor (q : Fifo) (slot : Nat) : Bool :=
  decide (¬ (q.prev.read (some slot) = none ∧ q.next.read (some slot) = none))

theorem still_live (r : Rep cfg b s) (live : x ∈ (b.lane d).items)
    (existing : row ∈ (b.lane d).index.rows) (key : row.key = x.key) :
    hasNeighbor ((b.lane d).links.get row.slot) x.slot = true ↔
      row.key ∈ ((b.lane d).items.erase x).map Item.key := by
  have there : x ∈ (b.lane d).queue row.key := List.mem_filter.mpr ⟨live, by simp [key]⟩
  have last := Fifo.empty_after_unlink ((r.lane d).linked _ existing)
    (List.mem_map_of_mem (f := Item.slot) there)
  have head := (unlink_links r live existing key row existing).head
  rw [Fifo.Table.unlink, Fifo.Table.get_put] at head
  rw [head] at last
  rw [hasNeighbor, decide_eq_true_eq, ← last]
  simp [List.filter_eq_nil_iff, List.mem_map]

def trim (b : Impl p cfg.priceWidth) (d : Side) (row : Row) (slot : Nat) :
    Option (Creation p cfg.priceWidth) :=
  let a := b.lane d
  if hasNeighbor (a.links.get row.slot) slot then
    some ⟨a.index, a.cache, b.levels, row.slot⟩
  else
    match b.levels.release row.slot with
    | none => none
    | some pool =>
      if a.cache = some row then
        (a.index.remove row (some d)).bind fun idx =>
          (idx.readAfter d row).map fun top => ⟨idx, top, pool, row.slot⟩
      else
        (a.index.remove row none).map fun idx => ⟨idx, a.cache, pool, row.slot⟩

structure Trimmed (cfg : Config) {p : Policy} (b : Impl p cfg.priceWidth) (d : Side)
    (resting : List Item) (a : Creation p cfg.priceWidth) : Prop where
  valid : a.index.OK
  covered : ∀ k, k ∈ Rows.keys a.index.rows ↔ k ∈ resting.map Item.key
  cache : a.top = Rows.top d a.index.rows
  pool : Pool.OK cfg.capacity a.pool
    ((a.index.rows ++ (b.lane d.flip).index.rows).map Row.slot)
  subset : a.index.rows ⊆ (b.lane d).index.rows

theorem trim_ok (r : Rep cfg b s) (live : x ∈ (b.lane d).items)
    (existing : row ∈ (b.lane d).index.rows) (key : row.key = x.key) :
    let next := (b.lane d).items.erase x
    ∃ a, trim b d row x.slot = some a ∧ Trimmed cfg b d next a := by
  let next := (b.lane d).items.erase x
  have v := r.lane d
  have coverage : ∀ k, k ∈ Rows.keys (b.lane d).index.rows ↔ k = row.key ∨ k ∈ next.map Item.key := by
    intro k
    rw [v.key_set, ((List.perm_cons_erase live).map Item.key).mem_iff,
      List.map_cons, List.mem_cons, key]
  dsimp only
  unfold trim
  dsimp only
  split
  next present =>
    have survives := (still_live r live existing key).mp present
    refine ⟨_, rfl, v.index, ?_, v.cache, r.levels d, fun _ h => h⟩
    intro k
    rw [coverage]
    exact ⟨fun e => e.elim (fun eq => eq.symm ▸ survives) id, Or.inr⟩
  next absent =>
    have last := mt (still_live r live existing key).mpr absent
    have slot : row.slot ∈ (b.rows d).map Row.slot := List.mem_map_of_mem
      (List.mem_append_left _ existing)
    obtain ⟨pool, released, ok, _⟩ := Pool.release_ok (r.levels d) slot
    rw [released]
    have complete : ∀ idx : Index p cfg.priceWidth, ∀ top, idx.OK →
        idx.rows = Rows.erase row.key (b.lane d).index.rows → top = Rows.top d idx.rows →
        Trimmed cfg b d next ⟨idx, top, pool, row.slot⟩ := by
      intro idx top valid erased correct
      refine ⟨valid, ?_, correct, ?_, ?_⟩
      · intro k
        have keys : Rows.keys idx.rows =
            (Rows.keys (b.lane d).index.rows).filter (fun y => y != row.key) := by
          rw [erased, Rows.erase, Rows.keys, Rows.keys, List.filter_map]
          rfl
        change k ∈ Rows.keys idx.rows ↔ _
        rw [keys, List.mem_filter, coverage, bne_iff_ne]
        constructor
        · rintro ⟨old, ne⟩; exact old.resolve_left ne
        · intro mem
          exact ⟨Or.inr mem, by rintro rfl; exact last mem⟩
      · rw [← map_erase (r.levels d).unique (x := row)
          (show row ∈ b.rows d from List.mem_append_left _ existing), Impl.rows,
          List.erase_append_left _ existing] at ok
        simp only [erased, Rows.erase_of_mem v.index.sorted existing]
        exact ok
      · simp only [erased]
        exact (Rows.erase_sub ..).subset
    dsimp only
    rw [v.cache]
    split
    next best =>
      obtain ⟨idx, eq, valid, edit, after⟩ := Index.pop_best v.index r.fit best
      rw [eq, Option.some_bind, after]
      exact ⟨_, rfl, complete idx _ valid edit rfl⟩
    next other =>
      obtain ⟨idx, eq, valid, edit, _⟩ :=
        Index.remove_ok (endpoint := none) v.index existing (by simp)
      rw [eq]
      have keep := Rows.top_erase_other v.index.sorted existing other
      exact ⟨_, rfl, complete idx _ valid edit (by rw [edit, keep])⟩

variable {xRow : Row} {a : Creation p cfg.priceWidth}

theorem trim_charge (r : Rep cfg b s) (live : xRow ∈ (b.lane d).index.rows) (slot : Nat)
    (done : trim b d xRow slot = some a) : a.index.nodes ≤ (b.lane d).index.nodes := by
  simp only [trim, (r.lane d).cache] at done
  split at done
  · cases done; exact Nat.le_refl _
  · cases h : b.levels.release xRow.slot with
    | none => rw [h] at done; contradiction
    | some pool =>
      rw [h] at done
      dsimp only at done
      split at done
      next top =>
        obtain ⟨idx, edit, next⟩ := Option.bind_eq_some.mp done
        obtain ⟨_, _, rfl⟩ := Option.map_eq_some.mp next
        exact Index.decrease (r.lane d).index live (by simp [top]) edit
      next other =>
        obtain ⟨idx, edit, rfl⟩ := Option.map_eq_some.mp done
        exact Index.decrease (r.lane d).index live (by simp) edit

end Mazesoba.Storage
