import Mazesoba.Storage.BitmapRead

/-! Eight lanes per block. Only usable, unoccupied slots have set bits.
The last block may be short, even at the 32-bit sentinel limit. -/

namespace Mazesoba.Storage.Blocks

def width (s : Nat) := (s + 7) / 8

def valid (s i : Nat) := 2 ^ min 8 (s - 8*i) - 1

/-- The C++ pool caches the mask computed from the remainder.
With no short block the quotient is one past the last block. -/
def cachedValid (s i : Nat) :=
  if i = s / 8 then 2 ^ (s % 8) - 1 else 255

theorem cachedValid_eq {s i : Nat} (inside : i < width s) :
    cachedValid s i = valid s i := by
  unfold width at inside
  unfold cachedValid valid
  split
  · rw [show min 8 (s - 8 * i) = s % 8 by omega]
  · rw [show min 8 (s - 8 * i) = 8 by omega]
    <;> rfl

def first (w : Nat) := Node.ctz 8 w.testBit

def pop (w : Nat) := w &&& (w-1)

def Mask (s i w : Nat) (xs : List Nat) : Prop :=
  ∀ j, w.testBit j = true ↔ j < 8 ∧ 8*i+j < s ∧ 8*i+j ∉ xs

variable {s i x w : Nat} {xs ys : List Nat}

theorem width_fits (small : s ≤ sentinel) : width s ≤ sentinel := by
  unfold width sentinel at *
  omega

theorem valid_bit (s i j : Nat) :
    (valid s i).testBit j = true ↔ j < 8 ∧ 8*i+j < s := by
  simp only [valid, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  omega

theorem base_valid (inside : i < width s) : (valid s i).testBit 0 = true := by
  unfold width at inside
  rw [valid_bit]; omega

theorem Mask.byte (h : Mask s i w xs) : w < 2^8 := by
  have eq : w % 2^8 = w := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow]
    by_cases small : j < 8
    · simp [small]
    · simp [small, Bool.eq_false_iff.mpr (fun bit => small ((h j).mp bit).1)]
  exact eq ▸ Nat.mod_lt w (show 0 < 2^8 by decide)

theorem Mask.perm (h : Mask s i w xs) (perm : xs.Perm ys) : Mask s i w ys := by
  intro j
  rw [h, perm.mem_iff]

theorem Mask.empty (h : Mask s i w xs) :
    w = valid s i ↔ ∀ x ∈ xs, x < s → x/8 ≠ i := by
  constructor
  · intro e x mem bound block
    have hit := (valid_bit s i (x%8)).mpr ⟨by omega, by omega⟩
    rw [← e, h, show 8*i+x%8 = x by omega] at hit
    exact hit.2.2 mem
  · intro vacant
    apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    rw [h, valid_bit]
    exact ⟨fun a => ⟨a.1, a.2.1⟩,
      fun a => ⟨a.1, a.2, fun mem => vacant _ mem a.2 (by omega)⟩⟩

theorem Mask.other_cons (h : Mask s i w xs) (ne : x/8 ≠ i) :
    Mask s i w (x :: xs) := by
  intro j
  rw [h, List.mem_cons, not_or]
  exact ⟨fun a => ⟨a.1, a.2.1, by omega, a.2.2⟩, fun a => ⟨a.1, a.2.1, a.2.2.2⟩⟩

theorem Mask.other_erase (h : Mask s i w xs) (ne : x/8 ≠ i) :
    Mask s i w (xs.erase x) := by
  intro j
  rw [h]
  apply and_congr_right
  intro lt
  rw [List.mem_erase_of_ne (by omega : 8*i+j ≠ x)]

theorem Mask.first_set (h : Mask s i w xs) (nz : w ≠ 0) :
    w.testBit (first w) = true ∧ ∀ j, j < first w → w.testBit j = false := by
  cases eq : (List.range 8).filter w.testBit with
  | nil =>
    apply False.elim
    apply nz
    apply Nat.eq_of_testBit_eq
    intro j
    have no : ¬ w.testBit j = true := fun bit =>
      List.filter_eq_nil_iff.mp eq j (List.mem_range.mpr ((h j).mp bit).1) bit
    simp [Bool.eq_false_iff.mpr no]
  | cons a rest =>
    have mem : a ∈ (List.range 8).filter w.testBit := by rw [eq]; simp
    obtain ⟨idx, bit⟩ := List.mem_filter.mp mem
    have lt := List.mem_range.mp idx
    have sorted : (a :: rest).Pairwise (· < ·) := eq ▸ List.Pairwise.filter _ List.pairwise_lt_range
    have earlier : ∀ j, j < a → w.testBit j = false := by
      intro j small
      apply Bool.eq_false_iff.mpr
      intro b
      have found : j ∈ (List.range 8).filter w.testBit :=
        List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), b⟩
      rw [eq] at found
      exact Nat.lt_asymm small ((List.pairwise_cons.mp sorted).1 _
        ((List.mem_cons.mp found).resolve_left (by omega)))
    rw [first, Node.ctz_first lt bit earlier]
    exact ⟨bit, earlier⟩

theorem Mask.take (h : Mask s i w xs) (nz : w ≠ 0) :
    let x := 8*i + first w
    x/8 = i ∧ x < s ∧ x ∉ xs ∧
      Mask s i (pop w) (x :: xs) ∧ pop w ≠ valid s i := by
  obtain ⟨bit, low⟩ := h.first_set nz
  obtain ⟨lt, bound, fresh⟩ := (h _).mp bit
  have updated : Mask s i (pop w) ((8*i + first w) :: xs) := by
    intro j
    rw [pop, Id.clear_first bit low, Bool.and_eq_true, h, decide_eq_true_eq,
      List.mem_cons, not_or, Nat.add_left_cancel_iff]
    exact ⟨fun a => ⟨a.1.1, a.1.2.1, a.2, a.1.2.2⟩,
      fun a => ⟨⟨a.1, a.2.1, a.2.2.2⟩, a.2.2.1⟩⟩
  exact ⟨by omega, bound, fresh, updated, fun eq =>
    updated.empty.mp eq _ List.mem_cons_self bound (by omega)⟩

theorem Mask.open_block (h : Mask s i (valid s i) xs) (inside : i < width s) :
    8*i < s ∧ 8*i ∉ xs ∧ Mask s i (valid s i - 1) (8*i :: xs) ∧
      valid s i - 1 ≠ valid s i := by
  have hit := base_valid inside
  have nz : valid s i ≠ 0 := by intro e; simp [e] at hit
  have zero : first (valid s i) = 0 := Node.ctz_first (by decide) hit (by intros; omega)
  have eq : pop (valid s i) = valid s i - 1 := by
    rw [pop, Nat.and_comm, valid, Nat.and_two_pow_sub_one_of_lt_two_pow]
    have : 0 < 2 ^ min 8 (s - 8*i) := Nat.pow_pos (by decide)
    omega
  simpa only [eq, zero, Nat.add_zero] using (h.take nz).2

theorem Mask.release (h : Mask s i w xs) (unique : xs.Nodup) (mem : x ∈ xs)
    (bound : x < s) (block : x/8 = i) :
    w.testBit (x%8) = false ∧ Mask s i (w ||| 2^(x%8)) (xs.erase x) ∧
      w ||| 2^(x%8) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Bool.eq_false_iff, ne_eq, h, show 8*i+x%8 = x by omega]
    exact fun a => a.2.2 mem
  · intro j
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, h,
      unique.mem_erase_iff]
    constructor
    · rintro (⟨lt, edge, fresh⟩ | rfl)
      · exact ⟨lt, edge, fun a => fresh a.2⟩
      · exact ⟨by omega, by omega, fun a => a.1 (by omega)⟩
    · rintro ⟨lt, edge, free⟩
      by_cases eq : 8*i+j = x
      · exact Or.inr (by omega)
      · exact Or.inl ⟨lt, edge, fun old => free ⟨eq, old⟩⟩
  · intro zero
    have : (w ||| 2^(x%8)).testBit (x%8) = true := by simp [Nat.testBit_or]
    simp [zero] at this

end Mazesoba.Storage.Blocks
