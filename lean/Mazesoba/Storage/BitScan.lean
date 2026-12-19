import Mazesoba.Storage.Tags

/-! The x86 and AArch64 masks feed the same trailing-zero scan.
Each iteration clears the lowest set bit of an unsigned word. -/

namespace Mazesoba.Storage.Id

def lanes (mask : Nat) : Nat → List Nat
  | 0 => []
  | k+1 =>
    if mask = 0 then []
    else Node.ctz 32 mask.testBit :: lanes (mask &&& (mask-1)) k

variable {mask : Nat}

private theorem enumerate {xs : List Nat} (hi : ∀ j, mask.testBit j → j < 12)
    (eq : (List.range 12).filter mask.testBit = xs)
    (fuel : Nat) (le : xs.length ≤ fuel) :
    lanes mask fuel = xs := by
  induction xs generalizing mask fuel with
  | nil =>
    have zero : mask = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have no : ¬ mask.testBit i = true :=
        fun hit => List.filter_eq_nil_iff.mp eq i (List.mem_range.mpr (hi i hit)) hit
      simp [Bool.eq_false_iff.mpr no]
    subst mask
    cases fuel <;> simp [lanes]
  | cons i is ih =>
    cases fuel with
    | zero => simp at le
    | succ k =>
      have sorted : (i :: is).Pairwise (· < ·) := eq ▸ List.Pairwise.filter _ List.pairwise_lt_range
      have tail := (List.pairwise_cons.mp sorted).1
      have live : i ∈ (List.range 12).filter mask.testBit := by rw [eq]; simp
      obtain ⟨inside, selected⟩ := List.mem_filter.mp live
      have small := List.mem_range.mp inside
      have nonzero : mask ≠ 0 := by intro he; simp [he] at selected
      have earlier : ∀ j, j < i → mask.testBit j = false := by
        intro j hj
        apply Bool.eq_false_iff.mpr
        intro bit
        have mem : j ∈ (List.range 12).filter mask.testBit :=
          List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), bit⟩
        rw [eq] at mem
        rcases List.mem_cons.mp mem with rfl | later
        · omega
        exact Nat.lt_asymm hj (tail _ later)
      have low := Node.ctz_first (n := 32) (bits := mask.testBit) (by omega) selected earlier
      rw [lanes, if_neg nonzero, low]
      refine congrArg (i :: ·) (ih ?_ ?_ k (Nat.le_of_succ_le_succ le))
      · intro j bit
        rw [clear_first selected earlier] at bit
        exact hi j (Bool.and_eq_true_iff.mp bit).1
      · have rest := List.filter_eq_self.mpr
          (show ∀ j ∈ is, decide (j ≠ i) = true from
            fun j mem => decide_eq_true (Nat.ne_of_gt (tail _ mem)))
        have next : (mask &&& (mask-1)).testBit =
            fun j => mask.testBit j && decide (j ≠ i) := funext (clear_first selected earlier)
        have smaller := congrArg (List.filter (fun j => decide (j ≠ i))) eq
        rw [List.filter_filter, List.filter_cons, rest] at smaller
        rw [next]
        simpa [Bool.and_comm] using smaller

theorem lanes_ok (t : Target) (bytes : Nat → Nat) (query : Nat) :
    let hits := tagMask t bytes query
    lanes hits 12 = (List.range 12).filter hits.testBit := by
  intro hits
  exact enumerate (fun i bit => ((tagMask_iff ..).mp bit).1) rfl _
    (Nat.le_trans (List.length_filter_le ..) (by simp))

def firstLane (mask : Nat) : Option Nat :=
  if mask = 0 then none else some (Node.ctz 32 mask.testBit)

theorem first_lane (t : Target) (bytes : Nat → Nat) (query : Nat) :
    let hits := tagMask t bytes query
    firstLane hits = (List.range 12).find? hits.testBit := by
  intro hits
  rw [← List.head?_filter, ← lanes_ok]
  unfold firstLane
  rw [lanes]
  split <;> rfl

end Mazesoba.Storage.Id
