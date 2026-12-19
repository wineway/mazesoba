import Mazesoba.Storage.Rows

/-! A traversal plan is the in-order sequence of leaf runs and actual
internal entries. A B+ guide never consumes a payload row. -/

namespace Mazesoba.Storage.Tree

inductive Run where
  | leaf (len : Nat)
  | separator
  deriving DecidableEq, Repr

def Run.len : Run → Nat
  | .leaf n => n
  | .separator => 1

def bridge (s : Nat) : List Run := if s = 1 then [.separator] else []

def weave (s : Nat) (sub : Shape → List Run) : List Shape → List Run
  | [] => []
  | t :: ts => sub t ++ (if ts.isEmpty then [] else bridge s ++ weave s sub ts)

def plan (s : Nat) : Nat → Shape → List Run
  | 0, .leaf n => [.leaf (n-s)]
  | h+1, .branch cs => weave s (plan s h) cs
  | _, _ => []

def width (rs : List Run) := (rs.map Run.len).sum

@[simp] theorem width_nil : width [] = 0 := rfl
@[simp] theorem width_cons (r : Run) (rs : List Run) : width (r::rs) = r.len + width rs := by
  simp [width]

@[simp] theorem width_append (xs ys : List Run) : width (xs ++ ys) = width xs + width ys := by
  induction xs <;> simp_all [Nat.add_assoc]

variable {s h d : Nat} {t : Shape} {cs : List Shape} {rs : List Run}

theorem bridge_size (pad : s ≤ 1) : width (bridge s) = s := by
  unfold bridge
  split
  · simp [Run.len]; omega
  · simp; omega

private theorem weave_width {sub : Shape → List Run} (pad : s ≤ 1)
    (positive : 0 < cs.length) (valid : ∀ c ∈ cs, width (sub c) + s = c.span) :
    width (weave s sub cs) + s = mass cs := by
  induction cs with
  | nil => simp at positive
  | cons c cs ih =>
    have head := valid c (by simp)
    rw [weave, mass_cons, width_append]
    cases cs with
    | nil => simpa
    | cons a as' =>
      have tail := ih (Nat.succ_pos _) (fun x hx => valid x (by simp [hx]))
      simp only [List.isEmpty_cons, Bool.false_eq_true, if_false, width_append, bridge_size pad]
      omega

theorem plan_size (hd : 2 ≤ d) (pad : s ≤ 1) (valid : Aligned d h t)
    (low : s ≤ t.used) (positive : 0 < h → 2 ≤ t.used) :
    width (plan s h t) + s = t.span := by
  induction h generalizing t with
  | zero =>
    cases t with
    | branch _ => simp [Aligned] at valid
    | leaf k => simp [plan, Run.len, Nat.sub_add_cancel (show s ≤ k from low)]
  | succ h ih =>
    cases t with
    | leaf _ => simp [Aligned] at valid
    | branch cs =>
      rw [span_branch, plan]
      have two : 2 ≤ cs.length := positive (Nat.succ_pos _)
      apply weave_width pad (by omega)
      intro x hx
      have g := branch_iff.mp valid x hx
      exact ih g.1 (Nat.le_trans (by omega) g.2.1) (fun _ => Nat.le_trans hd g.2.1)

structure Ends (rs : List Run) : Prop where
  first : ∃ n, rs.head? = some (.leaf n) ∧ 0 < n
  last : ∃ n, rs.getLast? = some (.leaf n) ∧ 0 < n

private theorem weave_ends {sub : Shape → List Run} (s : Nat) (pos : 0 < cs.length)
    (ok : ∀ c ∈ cs, Ends (sub c)) : Ends (weave s sub cs) := by
  induction cs with
  | nil => simp at pos
  | cons c cs ih =>
    have left := ok c (by simp)
    cases cs with
    | nil => simpa [weave] using left
    | cons a as' =>
      have right := ih (Nat.succ_pos _) (fun x hx => ok x (by simp [hx]))
      obtain ⟨i, first, ilo⟩ := left.first
      obtain ⟨j, last, jlo⟩ := right.last
      refine ⟨⟨i, ?_, ilo⟩, ⟨j, ?_, jlo⟩⟩
      · rw [weave, List.head?_append, first]; rfl
      · rw [weave]
        simp only [List.isEmpty_cons, Bool.false_eq_true, if_false, List.getLast?_append, last]
        rfl

theorem plan_ends (hd : 2 ≤ d) (pad : s ≤ 1) (valid : Aligned d h t)
    (live : s < t.span) (positive : 0 < h → 2 ≤ t.used) : Ends (plan s h t) := by
  induction h generalizing t with
  | zero =>
    cases t with
    | branch _ => simp [Aligned] at valid
    | leaf k =>
      rw [span_leaf] at live
      exact ⟨⟨_, rfl, Nat.sub_pos_of_lt live⟩, ⟨_, rfl, Nat.sub_pos_of_lt live⟩⟩
  | succ h ih =>
    cases t with
    | leaf _ => simp [Aligned] at valid
    | branch cs =>
      have two : 2 ≤ cs.length := positive (Nat.succ_pos _)
      rw [plan]
      apply weave_ends _ (by omega)
      intro x hx
      have g := branch_iff.mp valid x hx
      exact ih g.1 (Nat.lt_of_lt_of_le (by omega) (g.span_lower hd)) (fun _ => Nat.le_trans hd g.2.1)

private theorem weave_leaves {sub : Shape → List Run} (cs : List Shape)
    (ok : ∀ x ∈ cs, .separator ∉ sub x) : .separator ∉ weave 0 sub cs := by
  induction cs with
  | nil => simp [weave]
  | cons x cs ih =>
    have more := ih (fun y hy => ok _ (by simp [hy]))
    rw [weave]
    split <;> simp [bridge, more, ok x (by simp)]

theorem leaf_only (h : Nat) (t : Shape) : .separator ∉ plan 0 h t := by
  induction h generalizing t with
  | zero => cases t <;> simp [plan]
  | succ h ih =>
    cases t with
    | leaf _ => simp [plan]
    | branch cs => exact weave_leaves cs (fun x _ => ih x)

def chunks : List Run → Rows → Option (List Rows)
  | [], xs => if xs.isEmpty then some [] else none
  | r :: more, xs =>
    if r.len ≤ xs.length then
      (chunks more (xs.drop r.len)).map ((xs.take r.len) :: ·)
    else none

theorem chunks_ok {xs : Rows} (len : width rs = xs.length) :
    ∃ parts, chunks rs xs = some parts ∧ parts.flatten = xs ∧
      parts.map List.length = rs.map Run.len := by
  induction rs generalizing xs with
  | nil =>
    have nil : xs = [] := List.eq_nil_of_length_eq_zero len.symm
    subst xs
    exact ⟨[], rfl, rfl, rfl⟩
  | cons r rs ih =>
    rw [width_cons] at len
    have le : r.len ≤ xs.length := by omega
    obtain ⟨tail, eq, flat, counts⟩ := ih (xs := xs.drop r.len) (by rw [List.length_drop]; omega)
    refine ⟨xs.take r.len :: tail, by simp [chunks, le, eq], ?_, ?_⟩
    · rw [List.flatten_cons, flat, List.take_append_drop]
    · simp [counts, Nat.min_eq_left le]

def walk (z : Root d s) (xs : Rows) (side : Side) : Option Rows :=
  (chunks (plan s z.height z.shape) xs).map (fun parts => Rows.visit side parts.flatten)

theorem walk_ok {z : Root d s} {xs : Rows} (hd : 2 ≤ d) (pad : s ≤ 1) (h : z.OK)
    (len : xs.length = z.size) (side : Side) : walk z xs side = some (Rows.visit side xs) := by
  have w := plan_size hd pad h.aligned h.minLeaf h.minBranch
  unfold Root.size at len
  obtain ⟨parts, eq, flat, _⟩ := chunks_ok (xs := xs) (rs := plan s z.height z.shape) (by omega)
  simp [walk, eq, flat]

end Mazesoba.Storage.Tree
