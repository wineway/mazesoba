import Mazesoba.Storage.Traversal

/-! Local payload laws for the augmented shapes. All equations preserve
the slot in addition to the key. They also apply to arbitrary subtree
payloads during an internal rotation. -/

namespace Mazesoba.Storage.Tree

variable {d h i s : Nat} {a b t : Shape} {xs : Rows}

theorem weave_append (s : Nat) (sub : Shape → List Run) (l r : List Shape)
    (left : l ≠ []) (right : r ≠ []) :
    weave s sub (l ++ r) = weave s sub l ++ bridge s ++ weave s sub r := by
  induction l with
  | nil => contradiction
  | cons c cs ih =>
    cases cs with
    | nil => simp [weave, right]
    | cons u us =>
      specialize ih (by simp)
      rw [List.cons_append, weave, weave.eq_2 s sub c (u::us)]
      simp only [List.cons_append, List.isEmpty_cons, Bool.false_eq_true, if_false,
        List.append_assoc] at ih ⊢
      rw [ih]

/-- Splitting an internal node leaves its descendants in order. In a
B-tree the promoted row is exactly the bridge between the new nodes. -/
theorem internal_split {cs : List Shape} (s h : Nat) (lt : i < cs.length) (pos : 0 < i) :
    plan s (h+1) (.branch cs) =
      plan s (h+1) (.branch (cs.take i)) ++ bridge s ++ plan s (h+1) (.branch (cs.drop i)) := by
  simp only [plan]
  rw [← weave_append, List.take_append_drop]
  · exact List.ne_nil_of_length_pos (by simp; omega)
  · exact List.ne_nil_of_length_pos (by simp; omega)

/-- The cut exposes the left maximum in a B+ tree and promotes the
median in a B-tree. Use the same law backwards to merge a pair. -/
theorem payload_cut (cut : Division d h i t a b) (pad : s ≤ 1)
    (lo : s ≤ a.span) (hi : s ≤ b.span) (len : xs.length + s = t.span) :
    let left := xs.take (a.span-s)
    let median := (xs.drop (a.span-s)).take s
    let right := xs.drop a.span
    left.length + s = a.span ∧ median.length = s ∧ right.length + s = b.span ∧
      left ++ median ++ right = xs ∧
      (s = 1 → median = xs[a.span-1]?.toList) ∧
      (s = 0 → 0 < a.span → left.getLast? = xs[a.span-1]?) := by
  have mass := cut.payload
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.length_take]; omega
  · rw [List.length_take, List.length_drop]; omega
  · rw [List.length_drop]; omega
  · rw [← List.take_add, Nat.sub_add_cancel lo, List.take_append_drop]
  · rintro rfl
    have pos : a.span-1 < xs.length := by omega
    rw [List.drop_eq_getElem_cons pos, List.getElem?_eq_getElem pos]; rfl
  · rintro rfl pos
    rw [List.getLast?_eq_getElem?, List.length_take, Nat.sub_zero, Nat.min_eq_left (by omega),
      List.getElem?_take, if_pos (by omega)]

theorem leaf_median (m : Nat) (rows : Rows) (full : rows.length = 2*m+1) :
    ∃ pivot, rows[m]? = some pivot ∧
      rows.take m ++ pivot :: rows.drop (m+1) = rows ∧ (rows.drop (m+1)).length = m := by
  have live : m < rows.length := by omega
  exact ⟨rows[m], List.getElem?_eq_getElem live,
    by rw [← List.drop_eq_getElem_cons live, List.take_append_drop], by rw [List.length_drop]; omega⟩

theorem predecessor_replace (left : Rows) (pred sep : Row) (right : Rows) :
    let child := left ++ [pred]
    child.getLast? = some pred ∧
    (child ++ sep :: right).eraseIdx child.length =
      child.eraseIdx (child.length-1) ++ pred :: right := by
  dsimp only
  rw [List.getLast?_concat, List.eraseIdx_append_of_length_le (Nat.le_refl _),
    List.length_append, List.length_singleton, Nat.add_sub_cancel,
    List.eraseIdx_append_of_length_le (Nat.le_refl _)]
  simp

/-- The moved boundary child's payload is carried with its separator. -/
theorem rotate_right (left boundary right : Rows) (parent borrowed : Row) :
    (left ++ borrowed :: boundary) ++ parent :: right =
      left ++ borrowed :: (boundary ++ parent :: right) := by simp

theorem rotate_left (left boundary right : Rows) (parent borrowed : Row) :
    left ++ parent :: (boundary ++ borrowed :: right) =
      (left ++ parent :: boundary) ++ borrowed :: right := by simp

theorem bplus_min_direct (first : Row) (rest : Rows) (nonempty : rest ≠ []) :
    (first :: rest).getLast? = rest.getLast? := by
  cases rest with
  | nil => contradiction
  | cons _ _ => simp

/-- No repair can follow a direct endpoint deletion above the minimum. -/
theorem direct_leaf (d n s i : Nat) (room : d < n) (live : i+s < n)
    (ls rs : List Shape) :
    shrink d s 0 (.leaf n) i = some (.leaf (n-1)) ∧
    repair d ls (.leaf (n-1)) rs = some (ls ++ .leaf (n-1) :: rs) := by
  rw [shrink, if_pos live, repair.eq_def, if_pos (show d ≤ (Shape.leaf (n-1)).used from
    Nat.le_sub_one_of_lt room)]
  exact ⟨rfl,rfl⟩

end Mazesoba.Storage.Tree
