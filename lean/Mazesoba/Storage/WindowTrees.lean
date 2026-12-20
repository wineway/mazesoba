import Mazesoba.Storage.WindowRefinement

/-! Bind a window edit to the sparse tree operations. Each band either
retains its old tree, receives one existing row or loses an endpoint.
Both tree kinds share the proof. -/

namespace Mazesoba.Storage.Sliding

def band (low : Bool) := if low then Zone.low else Zone.high
def grows (f g : Frame) (low : Bool) := low == decide (f.start < g.start)
def boundary (g : Frame) (low add : Bool) :=
  if low then (if add then g.start - 1 else g.start)
  else if add then g.start + g.width else g.start + g.width - 1

variable {f g : Frame} {a : Locations} {keys : List Nat} {rows : Rows}
  {p : Policy} {w : Width} {z : Sparse p w} {x y : Row} {k : Nat}

/-- Neither edge can skip a live key. This also covers a move across
an empty interval that is wider than the window. -/
theorem step_separation (cut : f.head < f.width) (live : k ∈ keys) (goal : Nat) :
    let g := step f goal keys
    (f.start ≤ k → g.start ≤ k + 1) ∧
    (f.start + f.width ≤ k → g.start + g.width ≤ k + 1) ∧
    (k < f.start → k ≤ g.start) ∧
    (k < f.start + f.width → k ≤ g.start + g.width) := by
  unfold step
  by_cases stop : goal = f.start
  · simp only [stop, or_true, if_true]; omega
  rw [if_neg (by omega)]
  split
  · have cap := (travel_spec cut (show 0 < goal - f.start by omega) true keys).2.2.1 k live
    simp only [event, Frame.shift, if_true] at cap ⊢
    split at cap <;> try split at cap
    all_goals omega
  · have cap := (travel_spec cut (show 0 < f.start - goal by omega) false keys).2.2.1 k live
    simp only [event, Frame.shift, Bool.false_eq_true, if_false] at cap ⊢
    split at cap <;> try split at cap
    all_goals omega

private theorem route_band (f : Frame) (k : Nat) (low : Bool) :
    (f.route k).zone = band low ↔ if low then k < f.start else f.start + f.width ≤ k := by
  cases low <;> simp only [band, Bool.false_eq_true, if_false, if_true, Frame.route] <;>
    split <;> try split
  all_goals simp [Place.zone] <;> omega

/-- On the growing side the boundary key is new to the tree.
On the shrinking side it was already present if live. -/
theorem band_change (cut : f.head < f.width) (ok : Aligned f a keys)
    (live : k ∈ keys) (low : Bool) (goal : Nat)
    (moving : f.start ≠ (step f goal keys).start) :
    let g := step f goal keys
    let add := grows f g low
    let edge := boundary g low add
    let old := (a k).zone = band low
    let new := (relocate f g a k).zone = band low
    (new ↔ if add then k = edge ∨ old else k ≠ edge ∧ old) ∧
      (k = edge → (old ↔ add = false)) := by
  have move : goal ≠ f.start := fun h => moving (by simp [step, h])
  have width := (progress cut move keys).2.1
  have near := step_separation cut live goal
  dsimp only
  rw [relocate_ok cut ok goal _ live, ok k live, route_band, route_band]
  cases low <;> by_cases right : f.start < (step f goal keys).start <;>
    simp [grows, right, boundary] <;> omega

def endpoint (low : Bool) := if low then Side.buy else Side.sell

theorem near_edge (low : Bool)
    (edge : x.key = boundary g low false) (remains : g.policy.zone y.key = band low) :
    ahead (endpoint low) x.key y.key := by
  cases low <;> simp [Frame.policy, Policy.zone, band, boundary, ahead, endpoint] at edge remains ⊢
  all_goals split at remains <;> simp_all <;> omega

/-- The pure model identifies an affected row by key. The implementation
obtains that same row from an extremum, as justified by nearest_travel. -/
def editTree (z : Sparse p w) (f g : Frame) (rows : Rows) (low : Bool) :=
  if f.start = g.start then some z
  else
    let add := grows f g low
    match Rows.find (boundary g low add) rows with
    | none => some z
    | some x => if add then z.put x else z.pop (endpoint low)

private theorem row_equality {xs ys : Rows} (left : Rows.Strict xs) (right : Rows.Strict ys)
    (same : ∀ x, x ∈ xs ↔ x ∈ ys) : xs = ys :=
  ordered_ext (r := fun x y : Row => x.key < y.key) (fun _ _ => Nat.lt_asymm)
    (List.pairwise_map.mp left) (List.pairwise_map.mp right) same

theorem edit_tree (cut : f.head < f.width) (ok : Aligned f a keys)
    (sorted : Rows.Strict rows) (bound : Rows.Bounded w rows) (side : Rows.keys rows ⊆ keys)
    (low : Bool) (valid : z.OK) (before : z.rows = part a (band low) rows) (goal : Nat) :
    let g := step f goal keys
    ∃ out, editTree z f g rows low = some out ∧ out.OK ∧
      out.rows = part (relocate f g a) (band low) rows := by
  intro g
  by_cases stop : f.start = g.start
  · exact ⟨z, by simp [editTree, stop], valid, by rw [relocate, if_pos stop, before]⟩
  let add := grows f g low
  let edge := boundary g low add
  let after := part (relocate f g a) (band low) rows
  have post : Rows.Strict after := part_strict sorted _ _
  have keep (y : Row) : y ∈ z.rows ↔ y ∈ rows ∧ (a y.key).zone = band low := by
    rw [before]; simp [part]
  have change (y : Row) (hy : y ∈ rows) :=
    band_change cut ok (side (List.mem_map_of_mem hy)) low goal stop
  have member (y : Row) : y ∈ after ↔ y ∈ rows ∧
      (if add then y.key = edge ∨ y ∈ z.rows else y.key ≠ edge ∧ y ∈ z.rows) := by
    by_cases hy : y ∈ rows
    · simpa [after, part, hy, keep, add, edge] using (change y hy).1
    simp [after, part, hy]
  simp only [editTree, if_neg stop]
  cases hit : Rows.find (boundary g low (grows f g low)) rows with
  | none =>
    refine ⟨z, rfl, valid, row_equality valid.sorted post ?_⟩
    intro y
    rw [member, keep]
    by_cases hy : y ∈ rows
    · have ne : y.key ≠ edge := fun eq => Rows.find_miss.mp hit (List.mem_map.mpr ⟨y,hy,eq⟩)
      cases add <;> simp [ne, hy]
    simp [hy]
  | some x =>
    obtain ⟨live, key⟩ := (Rows.find_key_iff sorted).mp hit
    have source : x ∈ z.rows ↔ add = false := by
      rw [keep, and_iff_right live]
      exact (change x live).2 key
    have same (y : Row) (hy : y ∈ rows) (eq : y.key = edge) : y = x :=
      Option.some.inj (((Rows.find_key_iff sorted).mpr ⟨hy,eq⟩).symm.trans hit)
    by_cases insert : add = true
    · have fresh : x.key ∉ Rows.keys z.rows := by
        intro mem
        obtain ⟨j, hj, eq⟩ := List.mem_map.mp mem
        have ident := same j ((keep j).mp hj).1 (eq.trans key)
        rw [ident] at hj
        simp [insert] at source
        contradiction
      obtain ⟨out, put, good, written, _⟩ := Sparse.put_ok valid (bound x live)
      refine ⟨out, ?_, good, row_equality good.sorted post ?_⟩
      · simpa [show grows f g low = true from insert] using put
      intro y
      rw [written, Sparse.write, if_neg fresh, ← (Rows.insert_perm x z.rows).mem_iff,
        List.mem_cons, member, if_pos insert]
      constructor
      · rintro (rfl | mem)
        · exact ⟨live, .inl key⟩
        exact ⟨((keep y).mp mem).1, .inr mem⟩
      rintro ⟨hy, eq | mem⟩
      · exact .inl (same y hy eq)
      · exact .inr mem
    · have present := source.mpr (Bool.eq_false_iff.mpr insert)
      have top : Rows.top (endpoint low) z.rows = some x := by
        apply Rows.top_unique valid.sorted present
        intro y hy
        by_cases eq : y.key = edge
        · rw [same y ((keep y).mp hy).1 eq]
          simp [ahead]
        have remains : y ∈ after :=
          (member y).mpr ⟨((keep y).mp hy).1, by rw [if_neg insert]; exact ⟨eq,hy⟩⟩
        apply near_edge (g := g) low (by simpa [edge, Bool.eq_false_iff.mpr insert] using
          (show x.key = edge from key))
        exact part_zone (relocate_ok cut ok goal) side (band low) y remains
      obtain ⟨out, pop, good, written, _⟩ := Sparse.pop_ok valid top
      refine ⟨out, ?_, good, row_equality good.sorted post ?_⟩
      · simpa [show grows f g low = false from Bool.eq_false_iff.mpr insert] using pop
      intro y
      rw [written, member, if_neg insert, keep]
      by_cases mem : y ∈ rows <;> simp [Rows.erase, keep, show x.key = edge from key, mem,
        and_comm]

/-- Count the transient forest after the incoming row has been popped
and before the outgoing row is inserted. -/
def sparseCount (f : Frame) (keys : List Nat) := (keys.filter (fun k => !covered f k)).length

theorem entry_balance (f g : Frame) (keys : List Nat) :
    (crossings true f g keys).length ≤ sparseCount f keys ∧
      sparseCount f keys - (crossings true f g keys).length +
        (crossings false f g keys).length = sparseCount g keys := by
  induction keys with
  | nil => simp [sparseCount, crossings]
  | cons k keys ih =>
    unfold sparseCount crossings at *
    cases a : covered f k <;> cases b : covered g k <;>
      simp [List.filter_cons, a, b] at ih ⊢ <;> omega

theorem pool_budget {trees : List (Sparse p w)} {capacity : Nat}
    (valid : ∀ tree ∈ trees, tree.OK) (roots : trees.length ≤ p.trees)
    (count : keys.length ≤ capacity) (shape : Arena.entries trees =
      sparseCount f keys - (crossings true f g keys).length +
        (crossings false f g keys).length) :
    Arena.used trees + 2 ≤ p.capacity w capacity := by
  apply Arena.spare valid roots
  rw [shape, (entry_balance f g keys).2]
  exact Nat.le_trans (List.length_filter_le ..) count

end Mazesoba.Storage.Sliding
