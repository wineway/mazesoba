import Mazesoba.Storage.Search

/-! Masked memmove at lane granularity. Stores inside one block observe
the pre-block array, as in a masked load followed by a masked store. -/

namespace Mazesoba.Storage.Node

def interval (first last : Nat) := 2^last - 2^first

variable {first last cap w : Nat} {α β : Type}

theorem interval_bit (ord : first ≤ last) (i : Nat) :
    (interval first last).testBit i = true ↔ first ≤ i ∧ i < last := by
  have pos : 0 < 2^first := Nat.two_pow_pos _
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) ord
  have bit := Nat.testBit_two_pow_sub_succ (show 2^first-1 < 2^last by omega) i
  rw [Nat.sub_add_cancel pos, Nat.testBit_two_pow_sub_one] at bit
  simp [interval, bit, and_comm]

theorem interval_fits (bound : last < 64) (first : Nat) : interval first last < 2^64 := by
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show last ≤ 63 by omega)
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) le) (by decide)

theorem block_bit (ord : first ≤ last) (off j : Nat) :
    (interval first last >>> off).testBit j = true ↔ first ≤ off+j ∧ off+j < last := by
  rw [Nat.testBit_shiftRight, interval_bit ord]

def storeRight (mask start width : Nat) (a : Nat → α) (j : Nat) :=
  if start < j ∧ j ≤ start + width ∧ mask.testBit (j-1) then a (j-1) else a j

def storeLeft (mask start width : Nat) (a : Nat → α) (j : Nat) :=
  if start ≤ j ∧ j < start + width ∧ mask.testBit j then a (j+1) else a j

def down (m w : Nat) : Nat → (Nat → α) → Nat → α
  | 0, a => a
  | k+1, a => down m w k (storeRight m (k*w) w a)

def up (m w : Nat) : Nat → (Nat → α) → Nat → α
  | 0, a => a
  | k+1, a => storeLeft m (k*w) w (up m w k a)

theorem right_blocks (m w k : Nat) (a : Nat → α) (j : Nat) :
    down m w k a j = if 0 < j ∧ j ≤ k*w ∧ m.testBit (j-1) then a (j-1) else a j := by
  induction k generalizing a with
  | zero => simp only [down, Nat.zero_mul]; split <;> first | rfl | omega
  | succ k ih =>
    rw [down, ih, Nat.succ_mul]
    unfold storeRight
    split <;> split <;> split <;> first | rfl | omega | (simp_all <;> omega)

theorem left_blocks (m w k : Nat) (a : Nat → α) (j : Nat) :
    up m w k a j = if j < k*w ∧ m.testBit j then a (j+1) else a j := by
  induction k generalizing j with
  | zero => simp [up]
  | succ k ih =>
    rw [up, storeLeft, ih, ih, Nat.succ_mul]
    split <;> split <;> split <;> first | rfl | omega | (simp_all <;> omega)

def blocks (cap w : Nat) := (cap - 2) / w + 1

theorem block_bounds (lo : 2 ≤ cap) (pos : 0 < w) :
    (blocks cap w - 1)*w + 1 < cap ∧ cap - 1 ≤ blocks cap w * w := by
  have h := Nat.div_add_mod (cap-2) w
  rw [Nat.mul_comm] at h
  have lt := Nat.mod_lt (cap-2) pos
  rw [blocks, Nat.add_sub_cancel, Nat.succ_mul]
  omega

def shift (right : Bool) (cap w first last : Nat) (a : Nat → α) :=
  if right then down (interval first last) w (blocks cap w) a
  else up (interval first last) w (blocks cap w) a

def copy (right : Bool) (first last : Nat) (a : Nat → α) (j : Nat) :=
  if right then
    if first < j ∧ j ≤ last then a (j-1) else a j
  else
    if first ≤ j ∧ j < last then a (j+1) else a j

theorem shift_correct (lo : 2 ≤ cap) (pos : 0 < w) (ord : first ≤ last) (hi : last < cap)
    (right : Bool) (a : Nat → α) : shift right cap w first last a = copy right first last a := by
  have enough := (block_bounds lo pos).2
  funext j
  cases right
  · simp only [shift, copy, up, Bool.false_eq_true, if_false, left_blocks, interval_bit ord]
    split <;> split <;> first | rfl | omega
  · simp only [shift, copy, if_true, right_blocks, interval_bit ord]
    split <;> split <;> first | rfl | omega

/-- Keys move in eight-lane blocks and slots in sixteen-lane blocks.
The same pointwise contract works for a pair of split price columns. -/
theorem paired_shift (lo : 2 ≤ cap) (ord : first ≤ last) (hi : last < cap)
    (right : Bool) (keys : Nat → α) (slots : Nat → β) :
    (fun i => (shift right cap 8 first last keys i, shift right cap 16 first last slots i)) =
      copy right first last (fun i => (keys i, slots i)) := by
  rw [shift_correct lo (by decide) ord hi, shift_correct lo (by decide) ord hi]
  funext i
  unfold copy
  split <;> split <;> rfl

theorem split_shift (right : Bool) (first last : Nat) (keys : Nat → Nat) (j : Nat) :
    let hi := copy right first last (high ∘ keys) j
    let lo := copy right first last (low ∘ keys) j
    hi * 2^64 + lo = copy right first last keys j := by
  simp only [copy, Function.comp_apply]
  split <;> split <;> exact join_price _

end Mazesoba.Storage.Node
