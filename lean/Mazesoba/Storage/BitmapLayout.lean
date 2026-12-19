import Mazesoba.Storage.BitmapWords

/-! Coordinates of the C++ bitmap's contiguous word buffer. -/

namespace Mazesoba.Storage.Bitmap

/-- The number of significant bits in layer h is the number of words
in layer h-1. The formula avoids adding to a 32-bit width. -/
def count (width h : Nat) := if width = 0 then 0 else group h (width-1) + 1

def offset (width : Nat) : Nat → Nat
  | 0 => 0
  | h+1 => offset width h + count width (h+1)

variable {w h i x g : Nat}

theorem level_count (w h : Nat) :
    count w 0 = w ∧ count w (h+1) = (count w h + 63) / 64 := by
  unfold count
  rw [group_zero, group_next]
  split <;> omega

theorem occupied_count (live : x < w) (h : Nat) : group h x < count w h := by
  rw [count, if_neg (by omega)]
  exact Nat.lt_succ_of_le (monotone h (by omega))

theorem count_le (w h : Nat) : count w h ≤ w := by
  rw [count]
  split
  · omega
  next pos =>
    have le : group h (w-1) ≤ w-1 := Nat.div_le_self ..
    omega

theorem offset_le (w h : Nat) : offset w h ≤ h*w := by
  induction h with
  | zero => simp [offset]
  | succ h ih =>
    rw [offset, Nat.succ_mul]
    exact Nat.add_le_add ih (count_le ..)

theorem offset_mono (w : Nat) (lt : i ≤ h) : offset w i ≤ offset w h := by
  induction h with
  | zero => simp [Nat.eq_zero_of_le_zero lt]
  | succ h ih =>
    rcases Nat.eq_or_lt_of_le lt with eq | before
    · simp [eq]
    rw [offset]
    exact Nat.le_trans (ih (Nat.le_of_lt_succ before)) (Nat.le_add_right ..)

theorem layout (fit : w ≤ sentinel) :
    depth w ≤ 6 ∧ offset w (depth w) < 2^64 ∧
      (0 < w → count w (depth w) = 1 ∧ ∀ i, 0 < i → i < depth w → 1 < count w i) := by
  obtain ⟨le, size, prev⟩ := depth_bounds fit
  refine ⟨le, Nat.lt_of_le_of_lt (offset_le ..) ?_, ?_⟩
  · have := Nat.mul_le_mul_right w le
    unfold sentinel at fit
    omega
  · intro pos
    have nz : w ≠ 0 := Nat.ne_of_gt pos
    constructor
    · simp only [count, if_neg nz, group, Nat.div_eq_of_lt (show w-1 < 64^depth w by omega)]
    intro i ipos within
    have smaller := (prev pos).2 (by omega)
    have power := Nat.pow_le_pow_right (by decide : 0 < 64) (show i ≤ depth w - 1 by omega)
    have one : 1 ≤ group i (w-1) := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
      (by rw [Nat.one_mul]; omega)
    rw [count, if_neg nz]; omega

theorem address_safe (live : x < w) (h : Nat) (used : h < depth w) :
    let g := group (h+1) x
    offset w h + g < offset w (depth w) ∧
      ∀ i, h < i → offset w h + g < offset w i := by
  have below : offset w h + group (h+1) x < offset w (h+1) := by
    rw [offset]
    exact Nat.add_lt_add_left (occupied_count live _) _
  exact ⟨Nat.lt_of_lt_of_le below (offset_mono _ used),
    fun _ lt => Nat.lt_of_lt_of_le below (offset_mono _ lt)⟩

theorem selected_safe {xs : List Nat} (bound : ∀ x ∈ xs, x < w) (fit : w ≤ sentinel)
    (live : marked xs h i) : i < count w h ∧ i < sentinel := by
  obtain ⟨x, mem, rfl⟩ := occupied.mp live
  have le := occupied_count (bound _ mem) h
  exact ⟨le, Nat.lt_of_lt_of_le le (Nat.le_trans (count_le ..) fit)⟩

end Mazesoba.Storage.Bitmap
