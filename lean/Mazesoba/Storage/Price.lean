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

namespace Bitmap

/-- Split an ordered physical walk at the slot for the lowest price.
The two half-open spans exchange places when visiting bids. -/
def around (d : Side) (head : Nat) (raw : List Nat) :=
  let left := raw.filter (· < head)
  let right := raw.filter (head ≤ ·)
  if d = .buy then left ++ right else right ++ left

theorem around_mem (d : Side) (h i : Nat) (raw : List Nat) :
    i ∈ around d h raw ↔ i ∈ raw := by
  by_cases lt : i < h
  · cases d <;> simp [around, lt, Nat.not_le.mpr lt]
  · cases d <;> simp [around, lt, Nat.le_of_not_gt lt]

theorem around_order {d : Side} {head width : Nat} {raw : List Nat}
    (cut : head < width) (bounded : ∀ i ∈ raw, i < width) (sorted : raw.Pairwise (stronger d)) :
    (around d head raw).Pairwise fun a b =>
      stronger d (Ring.rank width head a) (Ring.rank width head b) := by
  have first : (raw.filter (· < head)).Pairwise fun a b =>
      stronger d (Ring.rank width head a) (Ring.rank width head b) := by
    apply List.pairwise_filter.mpr
    apply sorted.imp
    intro a b s ha hb
    cases d <;> simp [stronger, ahead, Ring.rank, Nat.not_le.mpr ha, Nat.not_le.mpr hb] at s ⊢ <;>
      omega
  have last : (raw.filter (head ≤ ·)).Pairwise fun a b =>
      stronger d (Ring.rank width head a) (Ring.rank width head b) := by
    apply List.pairwise_filter.mpr
    apply sorted.imp
    intro a b s ha hb
    cases d <;> simp [stronger, ahead, Ring.rank, ha, hb] at s ⊢ <;> omega
  cases d <;> simp only [around, if_true, reduceCtorEq, if_false]
  · refine List.pairwise_append.mpr ⟨first, last, ?_⟩
    intro i hi j hj
    have a : i < head := by simpa using (List.mem_filter.mp hi).2
    have b : head ≤ j := by simpa using (List.mem_filter.mp hj).2
    have := bounded j (List.mem_filter.mp hj).1
    simp [stronger, ahead, Ring.rank, Nat.not_le.mpr a, b]
    omega
  · refine List.pairwise_append.mpr ⟨last, first, ?_⟩
    intro i hi j hj
    have a : head ≤ i := by simpa using (List.mem_filter.mp hi).2
    have := bounded i (List.mem_filter.mp hi).1
    have b : j < head := by simpa using (List.mem_filter.mp hj).2
    simp [stronger, ahead, Ring.rank, a, Nat.not_le.mpr b]
    omega

/-- Once the current best bit has been cleared, scanning away from it
and wrapping once visits exactly the remaining prices, in order. The
removed bit is absent, so the same cut works in either direction. -/
theorem pop_circular {d : Side} {head width bit : Nat} {raw rest : List Nat}
    (cut : head < width) (bounded : ∀ i ∈ raw, i < width) (sorted : raw.Pairwise (stronger d))
    (best : around d head raw = bit :: rest) :
    around d bit (raw.filter (· != bit)) = rest := by
  have mem : ∀ i, i ∈ raw ↔ i = bit ∨ i ∈ rest := by
    intro i
    rw [← around_mem d head, best, List.mem_cons]
  have small := bounded bit ((mem bit).mpr (.inl rfl))
  have ordered := around_order cut bounded sorted
  rw [best] at ordered
  obtain ⟨first, later⟩ := List.pairwise_cons.mp ordered
  have kept : ∀ i ∈ raw.filter (· != bit), i < width :=
    fun i hi => bounded i (List.mem_filter.mp hi).1
  apply ordered_ext _ (around_order small kept (sorted.sublist List.filter_sublist))
  · apply later.imp_of_mem
    intro i j hi hj lt
    have left := first i hi
    have right := first j hj
    have h₁ := bounded i ((mem i).mpr (.inr hi))
    have h₂ := bounded j ((mem j).mpr (.inr hj))
    cases d <;> simp [stronger, ahead, Ring.rank] at left right lt ⊢ <;>
      split at left <;> repeat' split at left
    all_goals repeat' split at right
    all_goals repeat' split at lt
    all_goals repeat' split
    all_goals omega
  · intro i
    by_cases eq : i = bit
    · have absent : bit ∉ rest := fun h => (first _ h).2 rfl
      simp [around_mem, eq, absent]
    simp [around_mem, mem, eq]
  · intro i j ij ji
    cases d <;> simp [stronger, ahead] at ij ji <;> omega

end Bitmap

namespace Dense

/-- Project the physical bitmap in two spans. Inverting the slot gives
the key whose level ID must be read from the shared array. -/
def decodeRing (p : Policy) (head : Nat) (d : Side) (xs : Rows) (raw : List Nat) :=
  (Bitmap.around d head raw).mapM (fun i => Rows.find (p.start + Ring.rank p.width head i) xs)

variable {p : Policy} {head : Nat} {w : Width} {xs : Rows} {raw : List Nat}

theorem ring_order (ok : OK p w xs) (cut : head < p.width) (d : Side)
    (order : raw.Pairwise (Bitmap.stronger d))
    (marks : ∀ i, i ∈ raw ↔ i ∈ xs.map (cell p head)) :
    Bitmap.around d head raw = (Rows.visit d xs).map (cell p head) := by
  have bound : ∀ i ∈ raw, i < p.width := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((marks i).mp hi)
    exact Ring.pos_lt cut (ok.offset hx).2
  apply ordered_ext _ (Bitmap.around_order cut bound order)
  · apply List.pairwise_map.mpr
    apply (Rows.visit_strict ok.sorted d).imp_of_mem
    intro a b ha hb ord
    have ea := ok.offset (Rows.visit_mem.mp ha)
    have eb := ok.offset (Rows.visit_mem.mp hb)
    rw [cell, cell, Ring.rank_pos cut ea.2, Ring.rank_pos cut eb.2]
    cases d <;> simp [Bitmap.stronger, ahead] at ord ⊢ <;> omega
  · intro i
    simp only [Bitmap.around_mem, marks, List.mem_map, Rows.visit_mem]
  · intro a b ab ba
    cases d <;> simp [Bitmap.stronger, ahead] at ab ba <;> omega

theorem decode_ring (ok : OK p w xs) (cut : head < p.width) (d : Side)
    (order : raw.Pairwise (Bitmap.stronger d))
    (marks : ∀ i, i ∈ raw ↔ i ∈ xs.map (cell p head)) :
    decodeRing p head d xs raw = some (Rows.visit d xs) := by
  have same := ring_order ok cut d order marks
  rw [decodeRing, same]
  apply map_fetch (key := cell p head)
  intro x hx
  have live := Rows.visit_mem.mp hx
  rw [cell, Ring.rank_pos cut (ok.offset live).2, (ok.offset live).1]
  exact (Rows.find_key_iff ok.sorted).mpr ⟨live, rfl⟩

def ringVisit (p : Policy) (head : Nat) (d : Side) (xs : Rows) :=
  decodeRing p head d xs (Bitmap.visit d (Bitmap.marked (xs.map (cell p head)))
    (Bitmap.depth p.width) 0)

theorem ring_visit (ok : OK p w xs) (cut : head < p.width) (fit : p.width ≤ sentinel)
    (d : Side) : ringVisit p head d xs = some (Rows.visit d xs) := by
  apply decode_ring ok cut d (Bitmap.visit_sorted ..)
  intro i
  rw [Bitmap.visit_mem]
  apply and_iff_left_of_imp
  intro hi
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
  exact Bitmap.top_group (Ring.pos_lt cut (ok.offset hx).2) fit

theorem image_ring {image : Bitmap.Image}
    (valid : image.Valid (Bitmap.depth p.width) (Bitmap.marked (xs.map (cell p head))))
    (ok : OK p w xs) (cut : head < p.width) (fit : p.width ≤ sentinel) (d : Side) :
    decodeRing p head d xs (image.visit d (Bitmap.depth p.width) 0) =
      some (Rows.visit d xs) := by
  rw [Bitmap.Image.visit_ok valid d]
  · exact ring_visit ok cut fit d
  intro i hi
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
  exact Ring.pos_lt cut (ok.offset hx).2

theorem ring_pop (ok : OK p w xs) (cut : head < p.width) (fit : p.width ≤ sentinel)
    (d : Side) (q : Nat) :
    (ringVisit p head d (Rows.erase q xs)).bind List.head? = Rows.top d (Rows.erase q xs) := by
  rw [ring_visit (ok.erase q) cut fit, Rows.top_visit]
  rfl

end Dense
end Mazesoba.Storage
