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

/-- The grouped view of a sorted side has strictly ordered prices and
nonempty queues containing only orders at that price. -/
structure Canonical (d : Side) (ls : List Level) : Prop where
  same : ∀ l ∈ ls, ∀ o ∈ l.tail, o.price = l.head.price
  strict : ls.Pairwise fun a b =>
    before d a.head.price b.head.price = true ∧ a.head.price ≠ b.head.price

theorem group_canonical {d : Side} {xs : List Order} (sorted : Sorted d xs) :
    Canonical d (group xs) := by
  induction xs with
  | nil => constructor <;> simp [group]
  | cons x xs ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp sorted
    have canon := ih tail
    rw [group]
    cases eq : group xs with
    | nil => constructor <;> simp
    | cons l ls =>
      rw [eq] at canon
      have best : before d x.price l.head.price = true := by
        apply first
        rw [← flatten_group xs, eq]
        simp [flatten]
      obtain ⟨earlier, later⟩ := List.pairwise_cons.mp canon.strict
      simp only
      split
      next equal =>
        constructor
        · intro lev mem y hy
          rcases List.mem_cons.mp mem with rfl | h
          · rcases List.mem_cons.mp hy with rfl | h
            · exact equal.symm
            · exact (canon.same l (by simp) y h).trans equal.symm
          · exact canon.same lev (by simp [h]) y hy
        · exact List.pairwise_cons.mpr ⟨by simpa [equal] using earlier, later⟩
      next diff =>
        constructor
        · intro lev mem y hy
          rcases List.mem_cons.mp mem with rfl | h
          · contradiction
          · exact canon.same lev h y hy
        · refine List.pairwise_cons.mpr ⟨?_, canon.strict⟩
          intro k mem
          rcases List.mem_cons.mp mem with rfl | h
          · exact ⟨best, diff⟩
          obtain ⟨ordered, ne⟩ := earlier k h
          refine ⟨before_trans best ordered, ?_⟩
          intro same
          rw [same] at best
          apply ne
          have eqVal : l.head.price.val = k.head.price.val := by
            cases d <;> simp only [before, decide_eq_true_eq] at ordered best
            · exact Nat.le_antisymm best ordered
            · exact Nat.le_antisymm ordered best
          exact congrArg Price.mk eqVal

end Mazesoba
