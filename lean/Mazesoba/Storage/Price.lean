import Mazesoba.Storage.DenseImage

namespace Mazesoba.Storage

/-- One side of the price index. With hybrid disabled only high can
contain rows. Empty sparse ranges consume no arena slots. -/
structure Index (p : Policy) (w : Width) where
  low : Sparse p w
  cells : Rows
  high : Sparse p w
  image : Bitmap.Image
  deriving Repr

namespace Index

variable {p : Policy} {w : Width} {z : Index p w} {q : Nat} {x : Row} {d : Side}

structure OK (z : Index p w) : Prop where
  low : z.low.OK
  below : Within p .low z.low.rows
  dense : Dense.OK p w z.cells
  high : z.high.OK
  above : Within p .high z.high.rows
  marks : Dense.Tracks p z.cells z.image

def rows (z : Index p w) := z.low.rows ++ z.cells ++ z.high.rows

def blank (p : Policy) (w : Width) : Index p w := ⟨.blank p w, [], .blank p w, {}⟩

theorem blank_ok (p : Policy) (w : Width) : (blank p w).OK :=
  ⟨Sparse.blank_ok .., by simp [blank, Sparse.blank, Within],
    ⟨.nil, by simp [blank, Rows.Bounded], by simp [blank, Within]⟩, Sparse.blank_ok ..,
    by simp [blank, Sparse.blank, Within], Bitmap.Image.blank _⟩

theorem OK.sorted (h : z.OK) : Rows.Strict z.rows := by
  refine Rows.Strict.append ?_ h.high.sorted ?_
  · apply Rows.Strict.append h.low.sorted h.dense.sorted
    intro a ha b hb
    exact low_first (h.below _ ha) (by rw [h.dense.range _ hb]; decide)
  · intro a ha b hb
    rcases List.mem_append.mp ha with left | mid
    · exact low_first (h.below _ left) (by rw [h.above _ hb]; decide)
    exact high_last (h.dense.range _ mid) (h.above _ hb)

theorem OK.bound (h : z.OK) : Rows.Bounded w z.rows := by
  intro x hx
  simp only [rows, List.mem_append] at hx
  rcases hx with (a | b) | c
  · exact h.low.keys _ a
  · exact h.dense.bound _ b
  exact h.high.keys _ c

theorem tree_only (h : z.OK) (no : p.hybrid = false) : z.rows = z.high.rows := by
  have lo : z.low.rows = [] := List.eq_nil_iff_forall_not_mem.mpr fun a ha =>
    by have := h.below a ha; simp [Policy.zone, no] at this
  have mid : z.cells = [] := List.eq_nil_iff_forall_not_mem.mpr fun a ha =>
    by have := h.dense.range a ha; simp [Policy.zone, no] at this
  simp [rows, lo, mid]

def range (z : Index p w) : Zone → Rows
  | .low => z.low.rows
  | .dense => z.cells
  | .high => z.high.rows

theorem range_sub (z : Index p w) (j : Zone) : z.range j ⊆ z.rows := by
  cases j <;> intro a ha <;> simp [range] at ha <;> simp [rows, ha]

theorem OK.routed (h : z.OK) (mem : x ∈ z.rows) : x ∈ z.range (p.zone x.key) := by
  simp only [rows, List.mem_append] at mem
  rcases mem with (a | b) | c
  · rw [h.below x a]; exact a
  · rw [h.dense.range x b]; exact b
  · rw [h.above x c]; exact c

theorem OK.range_sorted (h : z.OK) (j : Zone) : Rows.Strict (z.range j) := by
  cases j
  · exact h.low.sorted
  · exact h.dense.sorted
  · exact h.high.sorted

theorem OK.routed_hit (h : z.OK) (q : Nat) :
    Rows.find q (z.range (p.zone q)) = Rows.find q z.rows := by
  cases hit : Rows.find q z.rows with
  | none =>
    apply Rows.find_miss.mpr
    intro occ
    obtain ⟨a, ha, eq⟩ := List.mem_map.mp occ
    exact Rows.find_miss.mp hit (List.mem_map.mpr ⟨a, range_sub _ _ ha, eq⟩)
  | some a =>
    obtain ⟨live, key⟩ := (Rows.find_key_iff h.sorted).mp hit
    subst q
    exact (Rows.find_key_iff (h.range_sorted _)).mpr ⟨h.routed live, rfl⟩

theorem OK.routed_top (h : z.OK) (hit : Rows.top d z.rows = some x) :
    Rows.top d (z.range (p.zone x.key)) = some x :=
  Rows.top_of_subset h.sorted (range_sub ..) (h.range_sorted _) hit (h.routed (Rows.top_mem hit))

def fetch (z : Index p w) (q : Nat) : Option (Option Row) :=
  match p.zone q with
  | .low => z.low.find q
  | .dense => some (Dense.get p z.cells (some (q-p.start)))
  | .high => z.high.find q

theorem fetch_ok (h : z.OK) (bound : q < 2^w.bits) :
    z.fetch q = some (Rows.find q z.rows) := by
  rw [fetch, ← h.routed_hit q]
  cases eq : p.zone q with
  | low => exact Sparse.find_ok h.low bound
  | high => exact Sparse.find_ok h.high bound
  | dense => simp [Dense.get, Nat.add_sub_of_le (dense_iff.mp eq).2.1, range]

def best (z : Index p w) (d : Side) : Option Row :=
  let middle := Dense.readBest p z.image d z.cells
  if d = .buy then
    (Rows.top d z.high.rows).or (middle.or (Rows.top d z.low.rows))
  else
    ((Rows.top d z.low.rows).or middle).or (Rows.top d z.high.rows)

theorem best_ok (h : z.OK) (fit : p.width ≤ sentinel) (d : Side) :
    z.best d = Rows.top d z.rows := by
  rw [best, Dense.read_best h.marks, Dense.best_ok h.dense fit]
  cases d <;> simp only [rows, Rows.top_append, if_true, reduceCtorEq, if_false]

/-- Validate the two leaf caches by walking to the actual endpoint runs. -/
def readBest (z : Index p w) (d : Side) : Option (Option Row) := do
  let lo ← z.low.best d
  let hi ← z.high.best d
  let mid := Dense.readBest p z.image d z.cells
  return if d = .buy then hi.or (mid.or lo) else (lo.or mid).or hi

theorem read_best (h : z.OK) (fit : p.width ≤ sentinel) (d : Side) :
    z.readBest d = some (Rows.top d z.rows) := by
  rw [readBest, Sparse.best_ok h.low, Sparse.best_ok h.high, ← best_ok h fit d]
  rfl

def visit (z : Index p w) (d : Side) : Option Rows := do
  let lo ← z.low.visit d
  let mid ← Dense.readAll p z.image d z.cells
  let hi ← z.high.visit d
  return if d = .buy then hi ++ mid ++ lo else lo ++ mid ++ hi

theorem visit_ok (h : z.OK) (fit : p.width ≤ sentinel) (d : Side) :
    z.visit d = some (Rows.visit d z.rows) := by
  rw [visit, Sparse.visit_ok h.low, Dense.read_all h.marks h.dense, Dense.visit_ok h.dense fit, Sparse.visit_ok h.high]
  cases d <;> simp [rows, Rows.visit]

def trees (z : Index p w) := if p.hybrid then [z.low,z.high] else [z.high]

theorem arena (h : z.OK) : (∀ t ∈ z.trees, t.OK) ∧
    Arena.entries z.trees ≤ z.rows.length := by
  unfold trees
  split <;> simp [h.low, h.high, Arena.entries, rows] <;> omega

theorem forest {a b : Index p w} (ha : a.OK) (hb : b.OK)
    (n : Nat) (total : a.rows.length + b.rows.length ≤ n) :
    Arena.used (a.trees ++ b.trees) + 2 ≤ p.capacity w n := by
  apply Arena.spare
  · intro t ht
    exact (List.mem_append.mp ht).elim ((arena ha).1 t) ((arena hb).1 t)
  · unfold trees Policy.trees
    split <;> simp
  · have join : Arena.entries (a.trees ++ b.trees) =
        Arena.entries a.trees + Arena.entries b.trees := by
      unfold trees
      split <;> simp [Arena.entries] <;> omega
    rw [join]
    exact Nat.le_trans (Nat.add_le_add (arena ha).2 (arena hb).2) total

def nodes (z : Index p w) := Arena.used z.trees

theorem paired (a b : Index p w) : Arena.used (a.trees ++ b.trees) = a.nodes + b.nodes := by
  cases h : p.hybrid <;> simp [nodes, trees, Arena.used, h, Nat.add_assoc]

end Index
end Mazesoba.Storage
