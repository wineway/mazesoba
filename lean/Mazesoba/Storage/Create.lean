import Mazesoba.Storage.Observe

/-! Level creation, the cached-price shortcut and a hit on an uncached
price. The latter may still split a sparse node. -/

namespace Mazesoba.Storage

variable {p : Policy} {w : Width} {cfg : Config} {b : Impl p cfg.priceWidth}
  {s : Book} {d : Side} {xs : Rows} {x : Row} {q : Nat}

def updateTop (d : Side) (x : Row) (current : Option Row) :=
  match current with
  | none => some x
  | some y => if before d ⟨y.key⟩ ⟨x.key⟩ then some y else some x

theorem top_insert (h : Rows.Strict xs) (fresh : x.key ∉ Rows.keys xs) (d : Side) :
    updateTop d x (Rows.top d xs) = Rows.top d (Rows.insert x xs) := by
  have strict := Rows.insert_strict h fresh
  have perm := Rows.insert_perm x xs
  have added : x ∈ Rows.insert x xs := perm.mem_iff.mp List.mem_cons_self
  cases old : Rows.top d xs with
  | none =>
    have empty := Rows.top_eq_nil.mp old
    subst xs
    cases d <;> rfl
  | some y =>
    have best := Rows.top_best h old
    rw [updateTop]
    split
    next keep =>
      symm
      apply Rows.top_unique strict (perm.mem_iff.mp (List.mem_cons_of_mem _ (Rows.top_mem old)))
      intro z hz
      rcases List.mem_cons.mp (perm.mem_iff.mpr hz) with rfl | mem
      · exact (before_ahead ..).mp keep
      · exact best _ mem
    next improve =>
      have better := before_of_not (Bool.eq_false_iff.mpr improve)
      symm
      apply Rows.top_unique strict added
      intro z hz
      rcases List.mem_cons.mp (perm.mem_iff.mpr hz) with rfl | mem
      · simp [ahead]
      exact ahead_trans ((before_ahead ..).mp better) (best _ mem)

structure Creation (p : Policy) (w : Width) where
  index : Index p w
  top : Option Row
  pool : Pool

def getLevel (cfg : Config) (b : Impl p cfg.priceWidth) (d : Side) (key : Nat) :
    Option (Creation p cfg.priceWidth) :=
  let a := b.lane d
  if a.cache.map Row.key = some key then some ⟨a.index, a.cache, b.levels⟩
  else match a.index.fetch key with
    | none => none
    | some (some old) => (a.index.put old).map fun idx => ⟨idx, a.cache, b.levels⟩
    | some none =>
      match b.levels.acquire cfg.capacity with
      | none => none
      | some (slot, next) =>
        let row : Row := ⟨key, slot⟩
        (a.index.put row).map fun idx => ⟨idx, updateTop d row a.cache, next⟩

structure Created (cfg : Config) {p : Policy} (b : Impl p cfg.priceWidth) (d : Side)
    (key : Nat) (a : Creation p cfg.priceWidth) : Prop where
  valid : a.index.OK
  covered : ∀ k, k ∈ Rows.keys a.index.rows ↔
    k = key ∨ k ∈ Rows.keys (b.lane d).index.rows
  cache : a.top = Rows.top d a.index.rows
  pool : Pool.OK cfg.capacity a.pool
    ((a.index.rows ++ (b.lane d.flip).index.rows).map Row.slot)

private theorem existing_level {idx : Index p cfg.priceWidth} (r : Rep cfg b s)
    (valid : idx.OK) (same : idx.rows = (b.lane d).index.rows)
    (live : q ∈ Rows.keys (b.lane d).index.rows) :
    Created cfg b d q ⟨idx, (b.lane d).cache, b.levels⟩ := by
  refine ⟨valid, ?_, by simp [same, (r.lane d).cache], ?_⟩
  · intro k
    rw [same]
    exact ⟨Or.inr, fun e => e.elim (fun eq => eq.symm ▸ live) id⟩
  · simp only [same]
    exact r.levels d

theorem get_level_ok (r : Rep cfg b s) (room : s.size < cfg.capacity)
    (bound : q < 2^cfg.priceWidth.bits) (d : Side) :
    ∃ a, getLevel cfg b d q = some a ∧ Created cfg b d q a := by
  have v := r.lane d
  unfold getLevel
  dsimp only
  split
  next shortcut =>
    rw [v.cache] at shortcut
    obtain ⟨row, hit, rfl⟩ := Option.map_eq_some.mp shortcut
    exact ⟨_, rfl, existing_level r v.index rfl (List.mem_map_of_mem (Rows.top_mem hit))⟩
  next other =>
    rw [Index.fetch_ok v.index bound]
    cases hit : Rows.find q (b.lane d).index.rows with
    | some row =>
      obtain ⟨mem, rfl⟩ := (Rows.find_key_iff v.index.sorted).mp hit
      obtain ⟨idx, eq, valid, same⟩ := Index.touch v.index mem
      exact ⟨⟨idx, (b.lane d).cache, b.levels⟩, by simp [eq],
        existing_level r valid same (List.mem_map_of_mem mem)⟩
    | none =>
      have free : ((b.rows d).map Row.slot).length < cfg.capacity := by
        rw [List.length_map]; exact Nat.lt_of_le_of_lt (r.levels_le d) room
      obtain ⟨slot, next, take, pool, _, _⟩ := Pool.acquire_ok (r.levels d) free
      let row : Row := ⟨q, slot⟩
      have fresh : row.key ∉ Rows.keys (b.lane d).index.rows := Rows.find_miss.mp hit
      obtain ⟨idx, eq, valid, edit⟩ := Index.fresh (x := row) v.index bound fresh
      have perm := Rows.insert_perm row (b.lane d).index.rows
      refine ⟨⟨idx, updateTop d row (b.lane d).cache, next⟩, ?_, valid, ?_, ?_, ?_⟩
      · simp only [take]
        rw [eq]; rfl
      · intro k
        simp only [edit, Rows.keys, ← (perm.map Row.key).mem_iff, List.map_cons, List.mem_cons]
        rfl
      · simp only [v.cache, edit]
        exact top_insert v.index.sorted fresh d
      · simp only [edit]
        exact pool.perm ((perm.append_right _).map Row.slot)

end Mazesoba.Storage
