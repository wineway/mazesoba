import Mazesoba.Storage.Rest

/-! Removing an arbitrary order can release its level only on the last
unlink. The cached extremum decides between erase and pop. -/

namespace Mazesoba.Storage

variable {p : Policy} {cfg : Config} {b : Impl p cfg.priceWidth} {s : Book} {d : Side}
  {row : Row} {x : Item}

def trim (b : Impl p cfg.priceWidth) (d : Side) (row : Row) (resting : List Item) :
    Option (Creation p cfg.priceWidth) :=
  let a := b.lane d
  if row.key ∈ resting.map Item.key then some ⟨a.index, a.cache, b.levels⟩ else
    match b.levels.release row.slot with
    | none => none
    | some pool =>
      if a.cache = some row then
        (a.index.remove row (some d)).map fun idx => ⟨idx, idx.after d row, pool⟩
      else
        (a.index.remove row none).map fun idx => ⟨idx, a.cache, pool⟩

structure Trimmed (cfg : Config) {p : Policy} (b : Impl p cfg.priceWidth) (d : Side)
    (resting : List Item) (a : Creation p cfg.priceWidth) : Prop where
  valid : a.index.OK
  covered : ∀ k, k ∈ Rows.keys a.index.rows ↔ k ∈ resting.map Item.key
  cache : a.top = Rows.top d a.index.rows
  pool : Pool.OK cfg.capacity a.pool
    ((a.index.rows ++ (b.lane d.flip).index.rows).map Row.slot)

theorem trim_ok (r : Rep cfg b s) (live : x ∈ (b.lane d).items)
    (existing : row ∈ (b.lane d).index.rows) (key : row.key = x.key) :
    let next := (b.lane d).items.erase x
    ∃ a, trim b d row next = some a ∧ Trimmed cfg b d next a := by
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
  next survives =>
    refine ⟨_, rfl, v.index, ?_, v.cache, r.levels d⟩
    intro k
    rw [coverage]
    exact ⟨fun e => e.elim (fun eq => eq.symm ▸ survives) id, Or.inr⟩
  next last =>
    have slot : row.slot ∈ (b.rows d).map Row.slot := List.mem_map_of_mem
      (List.mem_append_left _ existing)
    obtain ⟨pool, released, ok, _⟩ := Pool.release_ok (r.levels d) slot
    rw [released]
    have complete : ∀ idx : Index p cfg.priceWidth, ∀ top, idx.OK →
        idx.rows = Rows.erase row.key (b.lane d).index.rows → top = Rows.top d idx.rows →
        Trimmed cfg b d next ⟨idx, top, pool⟩ := by
      intro idx top valid erased correct
      refine ⟨valid, ?_, correct, ?_⟩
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
    dsimp only
    rw [v.cache]
    split
    next best =>
      obtain ⟨idx, eq, valid, edit, after⟩ := Index.pop_best v.index r.fit best
      rw [eq]
      exact ⟨_, rfl, complete idx _ valid edit after⟩
    next other =>
      obtain ⟨idx, eq, valid, edit, _⟩ :=
        Index.remove_ok (endpoint := none) v.index existing (by simp)
      rw [eq]
      have keep := Rows.top_erase_other v.index.sorted existing other
      exact ⟨_, rfl, complete idx _ valid edit (by rw [edit, keep])⟩

variable {xRow : Row} {a : Creation p cfg.priceWidth}

theorem trim_charge (r : Rep cfg b s) (live : xRow ∈ (b.lane d).index.rows) (items : List Item)
    (done : trim b d xRow items = some a) : a.index.nodes ≤ (b.lane d).index.nodes := by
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
        obtain ⟨idx, edit, rfl⟩ := Option.map_eq_some.mp done
        exact Index.decrease (r.lane d).index live (by simp [top]) edit
      next other =>
        obtain ⟨idx, edit, rfl⟩ := Option.map_eq_some.mp done
        exact Index.decrease (r.lane d).index live (by simp) edit

end Mazesoba.Storage
