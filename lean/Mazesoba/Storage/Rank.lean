import Mazesoba.Storage.Common

/-! The rank contract counts only live keys. No value is prescribed for
a physical lane past the live prefix. -/

namespace Mazesoba.Storage.Node

def Sorted (xs : List Nat) := xs.Pairwise (· ≤ ·)
def less (q x : Nat) := decide (x < q)
def rank (q : Nat) (xs : List Nat) := (xs.filter (less q)).length
def read (xs : List Nat) (stale : Nat → Nat) (i : Nat) := xs[i]?.getD (stale i)

variable {xs : List Nat} {q x i : Nat}

theorem rank_le (q : Nat) (xs : List Nat) : rank q xs ≤ xs.length :=
  List.length_filter_le ..

@[simp] theorem rank_nil (q : Nat) : rank q [] = 0 := rfl

@[simp] theorem rank_cons (q x : Nat) (xs : List Nat) :
    rank q (x :: xs) = (if x < q then 1 else 0) + rank q xs := by
  by_cases h : x < q <;> simp [rank, less, h, Nat.add_comm]

@[simp] theorem rank_append (q : Nat) (xs ys : List Nat) :
    rank q (xs ++ ys) = rank q xs + rank q ys := by simp [rank]

theorem rank_all (h : ∀ x ∈ xs, x < q) : rank q xs = xs.length := by
  unfold rank
  rw [List.filter_eq_self.mpr (by simpa [less] using h)]

theorem rank_zero (h : ∀ x ∈ xs, q ≤ x) : rank q xs = 0 := by
  unfold rank
  rw [List.filter_eq_nil_iff.mpr (by simpa [less] using h)]
  rfl

theorem rank_scan (h : Sorted xs) (q : Nat) :
    (xs.takeWhile (less q)).length = rank q xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp h
    by_cases lt : a < q
    · simp only [List.takeWhile_cons, show less q a from decide_eq_true lt, if_true,
        List.length_cons, ih tail, rank_cons, lt, Nat.add_comm]
    · have le : ∀ x ∈ a :: xs, q ≤ x := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | mem
        · omega
        exact Nat.le_trans (Nat.le_of_not_gt lt) (first x mem)
      rw [rank_zero le]
      simp [List.takeWhile_cons, less, lt]

theorem rank_iff (h : Sorted xs) (q : Nat) (hi : i < xs.length) :
    i < rank q xs ↔ xs[i] < q := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp h
    rw [rank_cons]
    by_cases lt : a < q
    · rw [if_pos lt]
      cases i with
      | zero => simp [lt]; omega
      | succ j =>
        have hj : j < xs.length := Nat.lt_of_succ_lt_succ hi
        rw [Nat.add_comm 1, Nat.succ_lt_succ_iff, List.getElem_cons_succ, ih tail hj]
    · have ge : ∀ x ∈ xs, q ≤ x := fun x hx => Nat.le_trans (Nat.le_of_not_gt lt) (first _ hx)
      rw [if_neg lt, rank_zero ge]
      cases i with
      | zero => simp [lt]
      | succ j => simp [Nat.not_lt_of_ge (ge _ (List.getElem_mem ..))]

theorem read_live (stale : Nat → Nat) (hi : i < xs.length) :
    read xs stale i = xs[i] := by simp [read, hi]

theorem count_live (q : Nat) (xs : List Nat) (cmp : Nat → Bool)
    (agree : ∀ i, (hi : i < xs.length) → cmp i = less q xs[i]) :
    ((List.range xs.length).filter cmp).length = rank q xs := by
  induction xs generalizing cmp with
  | nil => rfl
  | cons a xs ih =>
    have head := agree 0 (by simp)
    have tail := ih (cmp ∘ Nat.succ) (fun i hi => agree (i+1) (Nat.succ_lt_succ hi))
    rw [List.length_cons, List.range_succ_eq_map]
    by_cases h : a < q <;>
      simp [head, List.filter_map, tail, less, h, Nat.add_comm]

def scalar (q : Nat) : List Nat → Nat
  | a :: b :: c :: d :: xs =>
    if q ≤ d then (if a < q then 1 else 0) + (if b < q then 1 else 0) + (if c < q then 1 else 0)
    else 4 + scalar q xs
  | tail => (tail.takeWhile (less q)).length

theorem scalar_rank (q : Nat) (xs : List Nat) (h : Sorted xs) : scalar q xs = rank q xs := by
  match xs with
  | [] | [_] | [_,_] | [_,_,_] => exact rank_scan h q
  | a :: b :: c :: d :: tail =>
    obtain ⟨ab, ta⟩ := List.pairwise_cons.mp h
    obtain ⟨bc, tb⟩ := List.pairwise_cons.mp ta
    obtain ⟨cd, tc⟩ := List.pairwise_cons.mp tb
    obtain ⟨de, rest⟩ := List.pairwise_cons.mp tc
    rw [scalar]
    simp only [rank_cons]
    split
    next ge =>
      rw [rank_zero (xs := tail) (fun x hx => Nat.le_trans ge (de x hx)), if_neg (Nat.not_lt_of_ge ge)]
      omega
    next lt =>
      have ba := ab d (by simp)
      have bb := bc d (by simp)
      have cc := cd d (by simp)
      rw [scalar_rank q tail rest]
      simp only [if_pos (show a < q by omega), if_pos (show b < q by omega),
        if_pos (show c < q by omega), if_pos (show d < q by omega)]
      omega

end Mazesoba.Storage.Node
