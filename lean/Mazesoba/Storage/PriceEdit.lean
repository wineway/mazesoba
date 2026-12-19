import Mazesoba.Storage.Price

namespace Mazesoba.Storage

variable {p : Policy} {w : Width} {z : Index p w} {x : Row} {d : Side}
  {a : Zone} {xs ys ls rs : Rows}

theorem Within.write (h : Within p a xs) (zone : p.zone x.key = a) :
    Within p a (Sparse.write x xs) := by
  unfold Sparse.write
  split
  · exact h
  intro y hy
  rcases List.mem_cons.mp ((Rows.insert_perm x xs).mem_iff.mpr hy) with rfl | mem
  · exact zone
  exact h y mem

theorem Within.erase (h : Within p a xs) (q : Nat) :
    Within p a (Rows.erase q xs) := fun _ hy => h _ ((Rows.erase_sub ..).subset hy)

theorem Dense.OK.put (h : Dense.OK p w xs) (bound : x.key < 2^w.bits)
    (zone : p.zone x.key = .dense) : Dense.OK p w (Sparse.write x xs) := by
  have range := h.range.write zone
  unfold Sparse.write at *
  split
  · exact h
  next miss =>
    rw [if_neg miss] at range
    refine ⟨Rows.insert_strict h.sorted miss, ?_, range⟩
    intro y hy
    rcases List.mem_cons.mp ((Rows.insert_perm x xs).mem_iff.mpr hy) with rfl | mem
    · exact bound
    exact h.bound _ mem

namespace Index

private theorem segment (old : Rows.Strict (ls ++ xs ++ rs))
    (new : Rows.Strict (ls ++ Sparse.write x xs ++ rs))
    (place : x.key ∈ Rows.keys (ls ++ xs ++ rs) → x.key ∈ Rows.keys xs) :
    ls ++ Sparse.write x xs ++ rs = Sparse.write x (ls ++ xs ++ rs) := by
  unfold Sparse.write
  by_cases hit : x.key ∈ Rows.keys (ls ++ xs ++ rs)
  · rw [if_pos hit, if_pos (place hit)]
  · have notIn : x.key ∉ Rows.keys xs := by
      intro mem
      exact hit (by simp only [Rows.keys, List.map_append, List.mem_append]; exact .inl (.inr mem))
    rw [if_neg hit, if_neg notIn]
    rw [Sparse.write, if_neg notIn] at new
    apply Rows.strict_perm_eq new (Rows.insert_strict old hit)
    have sub := ((Rows.insert_perm x xs).symm.append_left ls).append_right rs
    exact sub.trans ((List.perm_middle.append_right rs).trans (Rows.insert_perm ..))

def put (z : Index p w) (x : Row) : Option (Index p w) :=
  match p.zone x.key with
  | .low => (z.low.put x).map fun l => {z with low := l}
  | .dense => some {z with
      cells := Sparse.write x z.cells
      image := Dense.add p z.image x z.cells}
  | .high => (z.high.put x).map fun u => {z with high := u}

theorem put_ok (h : z.OK) (bound : x.key < 2^w.bits) :
    ∃ out, z.put x = some out ∧ out.OK ∧ out.rows = Sparse.write x z.rows := by
  have place : x.key ∈ Rows.keys z.rows → x.key ∈ Rows.keys (z.range (p.zone x.key)) := by
    intro mem
    obtain ⟨r, hr, eq⟩ := List.mem_map.mp mem
    exact List.mem_map.mpr ⟨r, by rw [← eq]; exact h.routed hr, eq⟩
  have old := h.sorted
  rw [put]
  cases zone : p.zone x.key with
  | low =>
    rw [zone, range] at place
    obtain ⟨l, eq, ok, changeRows, _⟩ := Sparse.put_ok h.low bound
    have valid : OK {z with low := l} :=
      ⟨ok, by rw [changeRows]; exact h.below.write zone, h.dense, h.high, h.above, h.marks⟩
    refine ⟨_, by rw [eq]; rfl, valid, ?_⟩
    have next := valid.sorted
    simp only [rows, changeRows, List.append_assoc] at next old place ⊢
    exact segment (ls := []) (rs := z.cells ++ z.high.rows) old next place
  | dense =>
    rw [zone, range] at place
    have valid : OK {z with
        cells := Sparse.write x z.cells
        image := Dense.add p z.image x z.cells} :=
      ⟨h.low, h.below, h.dense.put bound zone, h.high, h.above, h.marks.add h.dense zone⟩
    exact ⟨_, rfl, valid, segment old valid.sorted place⟩
  | high =>
    rw [zone, range] at place
    obtain ⟨u, eq, ok, changeRows, _⟩ := Sparse.put_ok h.high bound
    have valid : OK {z with high := u} :=
      ⟨h.low, h.below, h.dense, ok, by rw [changeRows]; exact h.above.write zone, h.marks⟩
    refine ⟨_, by rw [eq]; rfl, valid, ?_⟩
    have next := valid.sorted
    simp only [rows, changeRows] at next old place ⊢
    have step := segment (x := x) (ls := z.low.rows ++ z.cells) (rs := []) (xs := z.high.rows)
      (by simpa only [List.append_nil]) (by simpa only [List.append_nil])
      (by simpa only [List.append_nil])
    simpa using step

theorem touch (h : z.OK) (live : x ∈ z.rows) :
    ∃ out, z.put x = some out ∧ out.OK ∧ out.rows = z.rows := by
  obtain ⟨out, eq, valid, rows⟩ := put_ok h (h.bound x live)
  exact ⟨out, eq, valid, by rw [rows, Sparse.write, if_pos (show x.key ∈ Rows.keys z.rows from List.mem_map_of_mem live)]⟩

theorem fresh (h : z.OK) (bound : x.key < 2^w.bits) (absent : x.key ∉ Rows.keys z.rows) :
    ∃ out, z.put x = some out ∧ out.OK ∧ out.rows = Rows.insert x z.rows := by
  obtain ⟨out, eq, valid, rows⟩ := put_ok h bound
  exact ⟨out, eq, valid, by rw [rows, Sparse.write, if_neg absent]⟩

def prune (t : Sparse p w) (key : Nat) (endpoint : Option Side) :=
  match endpoint with
  | none => t.erase key
  | some side => t.pop side

theorem prune_ok {t : Sparse p w} {endpoint : Option Side} (h : t.OK) (live : x ∈ t.rows)
    (endKey : ∀ side, endpoint = some side → Rows.top side t.rows = some x) :
    ∃ out, prune t x.key endpoint = some out ∧ out.OK ∧
      out.rows = Rows.erase x.key t.rows ∧ out.root.shape.nodes ≤ t.root.shape.nodes := by
  cases endpoint with
  | none => exact Sparse.erase_ok h live
  | some side => exact Sparse.pop_ok h (endKey side rfl)

/-- On a best-key removal use the surviving extremum of the same sparse
range or the bitmap path successor. The dense fallback skips the range
known to be empty before removal. -/
def after (z : Index p w) (d : Side) (x : Row) :=
  match p.zone x.key with
  | .low => (Rows.top d z.low.rows).or (z.best d)
  | .high => (Rows.top d z.high.rows).or (z.best d)
  | .dense =>
    (Dense.readNext p z.image d x z.cells).or
      (Rows.top d (if d = Side.buy then z.low.rows else z.high.rows))

private def nextSparse (z : Index p w) (tree : Sparse p w) (d : Side) :
    Option (Option Row) :=
  match tree.best d with
  | none => none
  | some none => z.readBest d
  | some (some row) => some (some row)

private theorem next_sparse {tree : Sparse p w} (valid : z.OK) (fit : p.width ≤ sentinel)
    (ok : tree.OK) (d : Side) :
    z.nextSparse tree d = some ((Rows.top d tree.rows).or (z.best d)) := by
  rw [nextSparse, Sparse.best_ok ok, read_best valid fit, best_ok valid fit]
  cases Rows.top d tree.rows <;> rfl

/-- A broken endpoint is a fault. Only a valid but empty range triggers
a fallback to the next price range. -/
def readAfter (z : Index p w) (d : Side) (x : Row) : Option (Option Row) :=
  match p.zone x.key with
  | .low => z.nextSparse z.low d
  | .high => z.nextSparse z.high d
  | .dense =>
    match Dense.readNext p z.image d x z.cells with
    | some row => some (some row)
    | none => (if d = .buy then z.low else z.high).best d

theorem read_after (valid : z.OK) (fit : p.width ≤ sentinel) (d : Side) (x : Row) :
    z.readAfter d x = some (z.after d x) := by
  rw [readAfter, after]
  cases p.zone x.key with
  | low => exact next_sparse valid fit valid.low d
  | high => exact next_sparse valid fit valid.high d
  | dense =>
    cases Dense.readNext p z.image d x z.cells with
    | some row => rfl
    | none =>
      cases d with
      | buy => exact Sparse.best_ok valid.low _
      | sell => exact Sparse.best_ok valid.high _

def remove (z : Index p w) (x : Row) (endpoint : Option Side) : Option (Index p w) :=
  match p.zone x.key with
  | .low => (prune z.low x.key endpoint).map fun l => {z with low := l}
  | .dense => some {z with
      cells := Rows.erase x.key z.cells
      image := z.image.change p.width false (Dense.bit p x)}
  | .high => (prune z.high x.key endpoint).map fun u => {z with high := u}

theorem remove_ok {endpoint : Option Side} (h : z.OK) (live : x ∈ z.rows)
    (endKey : ∀ side, endpoint = some side → Rows.top side z.rows = some x) :
    ∃ out, z.remove x endpoint = some out ∧ out.OK ∧
      out.rows = Rows.erase x.key z.rows ∧
      out.cells = Rows.erase x.key z.cells ∧
      out.low.rows = Rows.erase x.key z.low.rows ∧
      out.high.rows = Rows.erase x.key z.high.rows := by
  have routed := h.routed live
  have top := fun side eq => h.routed_top (endKey side eq)
  rw [remove]
  cases zone : p.zone x.key with
  | low =>
    rw [zone, range] at routed top
    obtain ⟨l, eq, good, edit, _⟩ := prune_ok h.low routed top
    have keepMid := Rows.no_other h.dense.range zone (by decide)
    have keepHigh := Rows.no_other h.above zone (by decide)
    refine ⟨{z with low := l}, by simp [eq], ⟨good, by rw [edit]; exact h.below.erase _,
      h.dense, h.high, h.above, h.marks⟩, ?_, keepMid.symm, edit, keepHigh.symm⟩
    simp [rows, keepMid, keepHigh, edit]
  | dense =>
    rw [zone, range] at routed
    have keepLow := Rows.no_other h.below zone (by decide)
    have keepHigh := Rows.no_other h.above zone (by decide)
    refine ⟨_, rfl, ⟨h.low, h.below, h.dense.erase _, h.high, h.above,
      h.marks.remove h.dense routed⟩, ?_, rfl,
      keepLow.symm, keepHigh.symm⟩
    simp [rows, keepLow, keepHigh]
  | high =>
    rw [zone, range] at routed top
    obtain ⟨u, eq, good, edit, _⟩ := prune_ok h.high routed top
    have keepMid := Rows.no_other h.dense.range zone (by decide)
    have keepLow := Rows.no_other h.below zone (by decide)
    refine ⟨{z with high := u}, by simp [eq], ⟨h.low, h.below, h.dense, good,
      by rw [edit]; exact h.above.erase _, h.marks⟩, ?_, keepMid.symm, keepLow.symm, edit⟩
    simp [rows, keepMid, keepLow, edit]

private theorem preceding_high (h : z.OK) (best : Rows.top .buy z.rows = some x)
    (notHigh : p.zone x.key ≠ .high) : z.high.rows = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro y hy
  have ord : y.key ≤ x.key := Rows.top_best h.sorted best y (range_sub z .high hy)
  have high := h.above y hy
  cases tag : p.zone x.key with
  | high => contradiction
  | low => exact Nat.not_lt_of_ge ord (low_first tag (by rw [high]; decide))
  | dense => exact Nat.not_lt_of_ge ord (high_last tag high)

private theorem preceding_low (h : z.OK) (best : Rows.top .sell z.rows = some x)
    (notLow : p.zone x.key ≠ .low) : z.low.rows = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro y hy
  have ord : x.key ≤ y.key := Rows.top_best h.sorted best y (range_sub z .low hy)
  exact Nat.not_lt_of_ge ord (low_first (h.below y hy) notLow)

theorem pop_best (h : z.OK) (fit : p.width ≤ sentinel) (best : Rows.top d z.rows = some x) :
    ∃ out, z.remove x (some d) = some out ∧ out.OK ∧ out.rows = Rows.erase x.key z.rows ∧
      out.readAfter d x = some (Rows.top d out.rows) := by
  obtain ⟨out, eq, ok, edit, mid, low, high⟩ :=
    remove_ok (endpoint := some d) h (Rows.top_mem best) (by simp [best])
  refine ⟨out, eq, ok, edit, ?_⟩
  rw [read_after ok fit, Option.some.injEq, after]
  cases zone : p.zone x.key with
  | dense =>
    have top := h.routed_top best
    rw [zone, range] at top
    rw [Dense.read_next ok.marks]
    simp only [mid, Dense.pop_ok h.dense fit top, rows, Rows.top_append, low, high]
    cases d with
    | buy =>
      have empty := preceding_high h best (by rw [zone]; decide)
      simp [empty, Rows.erase, Rows.top]
    | sell =>
      have empty := preceding_low h best (by rw [zone]; decide)
      simp [empty, Rows.erase, Rows.top]
  | low =>
    rw [best_ok ok fit]
    cases d with
    | sell =>
      simp only [rows, Rows.top_append, reduceCtorEq, if_false]
      cases Rows.top .sell out.low.rows <;> rfl
    | buy =>
      have empty := preceding_high h best (by rw [zone]; decide)
      have dense : z.cells = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro y hy
        have ord : y.key ≤ x.key := Rows.top_best h.sorted best y (range_sub z .dense hy)
        exact Nat.not_lt_of_ge ord (low_first zone (by rw [h.dense.range y hy]; decide))
      simp only [rows, Rows.top_append, high, mid, empty, dense, if_true]
      cases Rows.top .buy out.low.rows <;> rfl
  | high =>
    rw [best_ok ok fit]
    cases d with
    | buy =>
      simp only [rows, Rows.top_append, if_true]
      cases Rows.top .buy out.high.rows <;> rfl
    | sell =>
      have empty := preceding_low h best (by rw [zone]; decide)
      have dense : z.cells = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro y hy
        have ord : x.key ≤ y.key := Rows.top_best h.sorted best y (range_sub z .dense hy)
        exact Nat.not_lt_of_ge ord (high_last (h.dense.range y hy) zone)
      simp only [rows, Rows.top_append, low, mid, empty, dense, reduceCtorEq, if_false]
      cases Rows.top .sell out.high.rows <;> rfl

end Index
end Mazesoba.Storage
