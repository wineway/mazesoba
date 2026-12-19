import Mazesoba.Storage.Shrink
import Mazesoba.Storage.Shift

/-! The internal node columns are projections of the in-order tape.
Each right boundary contributes a maximum (B+) or an actual separator
(B-tree). The latter has no separator at the rightmost boundary. -/

namespace Mazesoba.Storage.Tree

def guides {α : Type} (xs : List α) : List Shape → List α
  | [] => []
  | t :: ts => xs[t.span - 1]?.toList ++ guides (xs.drop t.span) ts

def Large (cs : List Shape) := ∀ t ∈ cs, 2 ≤ t.span

variable {α : Type} {cs : List Shape} {xs : List α} {s i : Nat}

theorem Large.tail {c : Shape} (h : Large (c :: cs)) : Large cs :=
  fun t ht => h t (by simp [ht])

theorem guide_sublist (large : Large cs) (xs : List α) : (guides xs cs).Sublist xs := by
  induction cs generalizing xs with
  | nil => simp [guides]
  | cons t ts ih =>
    have big := large t (by simp)
    rw [guides]
    apply List.Sublist.trans ((ih large.tail (xs.drop t.span)).append_left _)
    have drop := List.drop_sublist (t.span-1) xs
    rwa [List.drop_eq_getElem?_toList_append, Nat.sub_add_cancel (by omega : 1 ≤ t.span)] at drop

theorem Large.bound (large : Large cs) : 2*cs.length ≤ mass cs := by
  induction cs with
  | nil => simp
  | cons t ts ih =>
    have := ih large.tail
    have := large t (by simp)
    rw [mass_cons, List.length_cons]
    omega

theorem guides_length (pad : s ≤ 1) (large : Large cs) (size : xs.length + s = mass cs) :
    (guides xs cs).length + s = cs.length := by
  induction cs generalizing xs with
  | nil => simp at size; simp [guides, size]
  | cons t ts ih =>
    have big := large t (by simp)
    rw [mass_cons] at size
    rw [guides]
    cases ts with
    | nil =>
      rw [mass_nil] at size
      have last : xs.length ≤ t.span := by omega
      rw [List.drop_eq_nil_of_le last, guides, List.append_nil]
      by_cases live : t.span - 1 < xs.length
      · rw [List.getElem?_eq_getElem live]
        simp; omega
      · rw [List.getElem?_eq_none (by omega)]
        simp; omega
    | cons y ys =>
      have tail := large.tail.bound
      rw [List.length_cons] at tail
      have live : t.span - 1 < xs.length := by omega
      have more := ih large.tail (xs := xs.drop t.span) (by rw [List.length_drop]; omega)
      rw [List.getElem?_eq_getElem live]
      simp only [Option.toList_some, List.singleton_append, List.length_cons] at more ⊢
      omega

/-- The two cases distinguish a B+ child maximum and an internal B-tree key. -/
theorem guide_boundary {t : Shape} (big : 2 ≤ t.span) (size : t.span ≤ xs.length) :
    ((xs.take t.span).getLast? = xs[t.span-1]?) ∧
    ((xs.take (t.span-1)) ++ xs[t.span-1]?.toList = xs.take t.span) := by
  have live : t.span - 1 < xs.length := by omega
  have split : xs.take t.span = xs.take (t.span-1) ++ [xs[t.span-1]] := by
    rw [← List.take_succ_eq_append_getElem live, Nat.sub_add_cancel (show 1 ≤ t.span by omega)]
  rw [split, List.getElem?_eq_getElem live, List.getLast?_concat]
  exact ⟨rfl, rfl⟩

variable {keys : List Nat} {q : Nat} {f : Focus}

theorem rank_take (sorted : Node.Sorted keys) (q k : Nat) :
    Node.rank q (keys.take k) = min k (Node.rank q keys) := by
  induction keys generalizing k with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp sorted
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, Node.rank_cons, ih tail]
      split
      · omega
      next ge =>
        rw [Node.rank_zero (fun y hy => Nat.le_trans (Nat.le_of_not_gt ge) (first y hy))]
        omega

theorem rank_drop (sorted : Node.Sorted keys) (q k : Nat) :
    Node.rank q (keys.drop k) = Node.rank q keys - k := by
  have sum := Node.rank_append q (keys.take k) (keys.drop k)
  rw [List.take_append_drop, rank_take sorted] at sum
  omega

theorem rank_found (strict : keys.Pairwise (· < ·)) (hit : keys[i]? = some q) :
    Node.rank q keys = i := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hit
  have sorted : Node.Sorted keys := strict.imp Nat.le_of_lt
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt (fun lt => Nat.lt_irrefl _ ((Node.rank_iff sorted _ hi).mp lt))
  by_cases z : i = 0
  · omega
  have hj : i - 1 < keys.length := by omega
  have earlier := List.pairwise_iff_getElem.mp strict (i-1) i hj hi (by omega)
  have := (Node.rank_iff sorted _ hj).mpr earlier
  omega

/-- The physical lower bound selects exactly the rank descent, including
the clamped last child for a new maximum. -/
theorem route_guides (large : Large cs) (sorted : Node.Sorted keys)
    (eq : route (Node.rank q keys) cs = some f) :
    min (Node.rank q (guides keys cs)) (cs.length - 1) = f.left.length := by
  induction cs generalizing keys f with
  | nil => simp [route] at eq
  | cons c cs ih =>
    have big := large c (by simp)
    rw [route] at eq
    split at eq
    next first =>
      cases eq
      by_cases nil : cs = []
      · simp [nil]
      have before := first.resolve_right (by simpa)
      have stop : ∀ x ∈ guides keys (c :: cs), q ≤ x := by
        intro x hx
        have sub := guide_sublist large.tail (keys.drop c.span)
        have all := sub.append_left keys[c.span-1]?.toList
        rw [← show keys.drop (c.span-1) = keys[c.span-1]?.toList ++ keys.drop c.span by
          rw [List.drop_eq_getElem?_toList_append, Nat.sub_add_cancel (by omega : 1 ≤ c.span)]] at all
        have mem := all.subset hx
        obtain ⟨j, hj, he⟩ := List.getElem_of_mem mem
        rw [← he, List.getElem_drop]
        exact Nat.le_of_not_gt (fun lt => by
          have := (Node.rank_iff sorted q _).mpr lt
          omega)
      simp [Node.rank_zero stop]
    next go =>
      have past : c.span ≤ Node.rank q keys := Nat.le_of_not_gt (fun lt => go (.inl lt))
      have high := Node.rank_le q keys
      have live : c.span-1 < keys.length := by omega
      have smaller := (Node.rank_iff sorted q live).mp (by omega)
      have pos : 0 < cs.length :=
        List.length_pos_iff.mpr (fun nil => go (.inr (by simp [nil])))
      obtain ⟨g, pick, rfl⟩ := Option.map_eq_some.mp eq
      rw [← rank_drop sorted] at pick
      have rec := ih large.tail (List.Pairwise.sublist (List.drop_sublist _ _) sorted) pick
      simp only [guides, List.getElem?_eq_getElem live, Option.toList_some, List.singleton_append,
        Node.rank_cons, if_pos smaller, List.length_cons]
      omega


theorem Routed.parts_at (r : Routed i cs f) :
    cs[f.left.length]? = some f.mid ∧ cs.take f.left.length = f.left := by
  rw [← r.source, Focus.parts, List.getElem?_append_right (Nat.le_refl _),
      List.take_append_of_le_length (Nat.le_refl _)]
  simp

/-- Each call uses a fresh local prefix. The result of an internal hit
in a B-tree points to the separator itself. -/
def locate (p : Policy) (w : Width) (d s q : Nat) (stale : Nat → Nat) :
    Nat → Shape → List Nat → Option Nat
  | 0, .leaf _, keys => some (Node.lower p w (2*d-s) q keys stale)
  | h+1, .branch cs, keys =>
    let index := min (Node.lower p w (2*d-s) q (guides keys cs) stale) (cs.length - 1)
    match cs[index]? with
    | none => none
    | some c =>
      let offset := mass (cs.take index)
      let boundary := offset + c.span - 1
      if s = 1 ∧ keys[boundary]? = some q then some boundary
      else
        (locate p w d s q stale h c ((keys.drop offset).take (c.span - s))).map (offset + ·)
  | _, _, _ => none

theorem locate_rank {w : Width} {d h : Nat} {t : Shape} (hd : 2 ≤ d) (pad : s ≤ 1)
    (valid : Aligned d h t) (nonempty : 0 < h → 2 ≤ t.used) (hi : t.used ≤ 2*d)
    (size : keys.length + s = t.span) (strict : keys.Pairwise (· < ·))
    (bounded : ∀ x ∈ keys, x < 2^w.bits) (query : q < 2^w.bits)
    (p : Policy) (stale : Nat → Nat) :
    locate p w d s q stale h t keys = some (Node.rank q keys) := by
  induction h generalizing t keys with
  | zero =>
    cases t with
    | branch _ => simp [Aligned] at valid
    | leaf k =>
      rw [span_leaf] at size
      change k ≤ 2*d at hi
      rw [locate, Node.lower_rank (by omega) (strict.imp Nat.le_of_lt) bounded query]
  | succ h ih =>
    cases t with
    | leaf _ => simp [Aligned] at valid
    | branch cs =>
      rw [span_branch] at size
      change cs.length ≤ 2*d at hi
      have all := branch_iff.mp valid
      have large : Large cs := fun x hx => Nat.le_trans hd ((all x hx).span_lower hd)
      have pos : 2 ≤ cs.length := nonempty (Nat.succ_pos h)
      have sub := guide_sublist large keys
      have gl := guides_length pad large size
      have sorted : Node.Sorted keys := strict.imp Nat.le_of_lt
      have gs : Node.Sorted (guides keys cs) := List.Pairwise.sublist sub sorted
      have len : (guides keys cs).length ≤ 2*d-s := by omega
      have bound := Node.lower_rank len gs (fun x hx => bounded x (sub.subset hx)) query p stale
      obtain ⟨f, pick, r⟩ := route_ok (Node.rank q keys) (cs := cs) (by omega)
      simp only [locate, bound, route_guides large sorted pick, r.parts_at.1, r.parts_at.2]
      split
      next direct => exact congrArg some (rank_found strict direct.2).symm
      next go =>
        let off := mass f.left
        let more := (keys.drop off).take (f.mid.span - s)
        have inside : more.Sublist keys :=
          (List.take_sublist ..).trans (List.drop_sublist ..)
        have big := large _ r.member
        have whole := r.mass
        have len' : more.length + s = f.mid.span := by
          simp only [more, off, List.length_take, List.length_drop]
          omega
        have child := all _ r.member
        have eq := ih child.1 (fun _ => Nat.le_trans hd child.2.1) child.2.2 len'
          (strict.sublist inside) (fun x hx => bounded x (inside.subset hx))
        have rel := r.position
        have endPos := r.bounds s pad (by rw [← size]; exact Nat.add_le_add_right (Node.rank_le ..) _)
        have localRank : off + Node.rank q more = Node.rank q keys := by
          unfold more off
          rw [rank_take (List.Pairwise.sublist (List.drop_sublist ..) sorted),
              rank_drop sorted]
          omega
        change (locate _ _ _ _ _ _ _ _ more).map (off + ·) = _
        rw [eq]
        exact congrArg some localRank

end Mazesoba.Storage.Tree
