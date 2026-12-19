import Mazesoba.Storage.Ids
import Mazesoba.Storage.X86

/-! Twelve live tag lanes share a sixteen-byte load with an overflow counter.
The high four bytes are universally quantified, including for tag zero. -/

namespace Mazesoba.Storage.Id

def weights (hits : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => 2^k * (if hits k then 1 else 0) + weights hits k

theorem weights_fit (hits : Nat → Bool) (k : Nat) : weights hits k < 2^k := by
  induction k with
  | zero => simp [weights]
  | succ k ih =>
    rw [weights, Nat.pow_succ]
    split <;> simp only [Nat.mul_zero, Nat.mul_one] <;> omega

theorem weight_bit (hits : Nat → Bool) (k j : Nat) :
    (weights hits k).testBit j = (decide (j < k) && hits j) := by
  induction k with
  | zero => simp [weights]
  | succ k ih =>
    rw [weights, Nat.testBit_two_pow_mul_add _ (weights_fit hits k)]
    split
    next lt => simp [ih, lt, Nat.lt_succ_of_lt lt]
    next ge =>
      by_cases eq : j = k
      · subst j
        cases h : hits k <;> simp [h]
      · have small : (if hits k then 1 else 0 : Nat) < 2^(j-k) := by
          have := Nat.one_lt_two_pow (show j-k ≠ 0 by omega)
          split <;> omega
        simp [Nat.testBit_lt_two_pow small, show ¬ j < k+1 by omega]

def sseMask (hits : Nat → Bool) := weights hits 16 &&& (2^12 - 1)

def neonMask (hits : Nat → Bool) :=
  let high := fun j => decide (j < 4) && hits (8+j)
  weights hits 8 ||| (weights high 8 <<< 8)

theorem mask_equivalence (hits : Nat → Bool) :
    sseMask hits = weights hits 12 ∧ neonMask hits = weights hits 12 := by
  constructor
  · apply Nat.eq_of_testBit_eq
    intro i
    simp only [sseMask, Nat.testBit_and, Nat.testBit_two_pow_sub_one, weight_bit]
    by_cases lt : i < 12
    · simp [lt, show i < 16 by omega]
    · simp [lt]
  · apply Nat.eq_of_testBit_eq
    intro i
    simp only [neonMask, Nat.testBit_or, Nat.testBit_shiftLeft, weight_bit]
    by_cases lt : i < 8
    · simp [lt, show ¬i ≥ 8 by omega, show i < 12 by omega]
    · rw [Nat.add_sub_of_le (Nat.le_of_not_lt lt)]
      by_cases live : i < 12
      · simp [lt, Nat.le_of_not_lt lt, live, show i-8 < 4 by omega, show i-8 < 8 by omega]
      · simp [lt, live, show ¬ i-8 < 4 by omega]

def tagMask (target : Target) (bytes : Nat → Nat) (tag : Nat) :=
  let hits := fun i => bytes i == tag
  match target with
  | .scalar => weights hits 12
  | .neon => neonMask hits
  | _ => sseMask hits

theorem tagMask_iff (target : Target) (bytes : Nat → Nat) (tag i : Nat) :
    (tagMask target bytes tag).testBit i = true ↔ i < 12 ∧ bytes i = tag := by
  cases target <;>
    simp [tagMask, (mask_equivalence _).1, (mask_equivalence _).2, weight_bit]

theorem counters_inert (t : Target) (a b : Nat → Nat) (tag : Nat)
    (equal : ∀ i, i < 12 → a i = b i) : tagMask t a tag = tagMask t b tag := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [tagMask_iff, tagMask_iff]
  exact and_congr_right fun lt => by rw [equal i lt]

def bytesAt (p : IdPolicy) (n : Nat) (xs : Table) (g : Nat) (counter : Nat → Nat) (i : Nat) :=
  if i < 12 then
    match byAddr xs ⟨g,i⟩ with
    | some x => tag p n (mixId x.key) g
    | none => 0
  else counter (i-12)

theorem live_tag {m : Maker} {n : Nat} {xs : Table} {x : Cell}
    (h : Sane (.grouped m) n xs) (hx : x ∈ xs) (t : Target)
    (counter : Nat → Nat) (query : Nat) :
    (tagMask t (bytesAt (.grouped m) n xs x.addr.group counter) query).testBit x.addr.lane = true ↔
      tag (.grouped m) n (mixId x.key) x.addr.group = query := by
  have live : x.addr.lane < 12 := (h.inside x hx).2
  rw [tagMask_iff, and_iff_right live]
  simp only [bytesAt, if_pos live, byAddr, find_key h.unique hx]

theorem zero_tag {m : Maker} (n : Nat) (xs : Table) (t : Target)
    (counter : Nat → Nat) (g i : Nat) :
    (tagMask t (bytesAt (.grouped m) n xs g counter) 0).testBit i = true ↔
      i < 12 ∧ (⟨g,i⟩ : Addr) ∉ xs.map Cell.addr := by
  rw [tagMask_iff]
  apply and_congr_right
  intro live
  have zero : byAddr xs ⟨g,i⟩ = none ↔ (⟨g,i⟩ : Addr) ∉ xs.map Cell.addr := by
    simp [byAddr, List.find?_eq_none]
  rw [← zero]
  simp only [bytesAt, if_pos live]
  cases byAddr xs ⟨g,i⟩ with
  | none => simp
  | some x =>
    have h := (tag_displaced m n (mixId x.key) g).1
    simp [Nat.ne_of_gt h]

/-- The bit scan removes exactly the selected candidate. -/
theorem clear_first {hits i : Nat} (selected : hits.testBit i = true)
    (first : ∀ j, j < i → hits.testBit j = false) (j : Nat) :
    (hits &&& (hits-1)).testBit j = (hits.testBit j && decide (j ≠ i)) := by
  rw [Nat.testBit_and]
  induction i generalizing hits j with
  | zero =>
    rw [Nat.testBit_zero, decide_eq_true_eq] at selected
    cases j with
    | zero => simp [Nat.testBit_zero, selected, show (hits-1)%2 = 0 by omega]
    | succ j => simp [Nat.testBit_succ, show (hits-1)/2 = hits/2 by omega]
  | succ i ih =>
    have zero := first 0 (by omega)
    have even := zero
    rw [Nat.testBit_zero, decide_eq_false_iff_not] at even
    rw [Nat.testBit_succ] at selected
    have positive : 0 < hits := by
      cases hits with
      | zero => simp at selected
      | succ h => omega
    cases j with
    | zero => simp [zero]
    | succ j =>
      simp only [Nat.testBit_succ, show (hits-1)/2 = hits/2 - 1 by omega, ne_eq, Nat.succ.injEq]
      exact ih selected (fun k lt => by rw [← Nat.testBit_succ]; exact first _ (by omega)) j

end Mazesoba.Storage.Id
