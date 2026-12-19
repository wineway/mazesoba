import Mazesoba.Book

/-! Conversion to the price map view. Every level has a head and a FIFO tail. -/

namespace Mazesoba

structure Level where
  head : Order
  tail : List Order
  deriving DecidableEq, Repr

def flatten (levels : List Level) : List Order :=
  levels.flatMap fun l => l.head :: l.tail

def group : List Order → List Level
  | [] => []
  | o :: os =>
    match group os with
    | [] => [⟨o, []⟩]
    | l :: ls =>
      if o.price = l.head.price then ⟨o, l.head :: l.tail⟩ :: ls
      else ⟨o, []⟩ :: l :: ls

theorem flatten_group (xs : List Order) : flatten (group xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [group]
    cases he : group xs with
    | nil => rw [he] at ih; simp [flatten] at ih; simp [flatten, ← ih]
    | cons l ls =>
      rw [he] at ih
      simp [flatten] at ih
      simp only
      split <;> simp [flatten, ← ih]

private theorem group_run (o : Order) (os rest : List Order) (ls : List Level)
    (same : ∀ x ∈ os, x.price = o.price)
    (next : ∀ l ∈ ls, o.price ≠ l.head.price)
    (ih : group rest = ls) :
    group (o :: (os ++ rest)) = ⟨o, os⟩ :: ls := by
  induction os generalizing o with
  | nil =>
    rw [List.nil_append, group, ih]
    cases ls with
    | nil => rfl
    | cons l ls => simp [next l (by simp)]
  | cons a os ind =>
    have h := same a (by simp)
    have rec := ind a (fun x hx => (same x (by simp [hx])).trans h.symm)
      (by simpa [h] using next)
    rw [List.cons_append, group, rec]
    simp [h]

theorem group_flatten (ls : List Level)
    (same : ∀ l ∈ ls, ∀ o ∈ l.tail, o.price = l.head.price)
    (unique : ls.Pairwise fun a b => a.head.price ≠ b.head.price) :
    group (flatten ls) = ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp unique
    exact group_run l.head l.tail (flatten ls) ls (same l (by simp)) head
      (ih (fun x hx => same x (by simp [hx])) tail)

end Mazesoba
