import Mazesoba.Storage.Bitmap

/-! Materialize sparse 64-bit words at coordinates (height, group). A zero
entry and an absent entry decode to the same 64-bit word. -/

namespace Mazesoba.Storage.Bitmap

def edit (set : Bool) (w bit : Nat) :=
  if set then w ||| 2^bit else w &&& ((2^64-1) ^^^ 2^bit)

variable {i j h g x k : Nat} {set : Bool} {m : Mark}

theorem edit_bit (set : Bool) {w : Nat} (fit : w < 2^64) (bit : i < 64) (j : Nat) :
    (edit set w i).testBit j = if i = j then set else w.testBit j := by
  by_cases small : j < 64
  · cases set <;> simp only [edit, Bool.false_eq_true, if_false, if_true,
        Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow,
        Nat.testBit_two_pow_sub_one, decide_eq_true small] <;>
      by_cases eq : i = j <;> simp [eq]
  · have dead := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) (show 64 ≤ j by omega)))
    have ne : i ≠ j := by omega
    cases set <;> simp [edit, Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow, ne, dead]

private theorem same_bit (bound : j < 64) :
    64*g+j = group h x ↔ g = group (h+1) x ∧ group h x % 64 = j := by
  rw [group_next]; omega

theorem word_alter (set : Bool) (m : Mark) (x h g : Nat) :
    word (alter set m x) h g =
      if g = group (h+1) x ∧ reaches set m x h then
        edit set (word m h g) (group h x % 64)
      else word m h g := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [apply_ite (fun w : Nat => w.testBit j), edit_bit _ (word_fits ..) (by omega)]
  by_cases small : j < 64
  · have eq := same_bit (g := g) (h := h) (x := x) small
    simp only [word, Id.weight_bit, decide_eq_true small, Bool.true_and, alter, eq]
    by_cases member : g = group (h+1) x <;> by_cases hit : group h x % 64 = j <;>
      cases active : reaches set m x h <;> simp [member, hit, active]
  · simp [word, Id.weight_bit, small, show group h x % 64 ≠ j by omega]

theorem stop_edit (set : Bool) (m : Mark) (x h : Nat) :
    let old := word m h (group (h+1) x)
    stopWord set m x h = if set then old else edit set old (group h x % 64) := by
  cases set with
  | true => simp only [stopWord, if_true]
  | false =>
    simp only [stopWord, Bool.false_eq_true, if_false]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [edit_bit _ (word_fits ..) (by omega)]
    by_cases small : j < 64
    · have eq := same_bit (g := group (h+1) x) (x := x) (h := h) small
      simp only [word, Id.weight_bit, decide_eq_true small, Bool.true_and]
      by_cases same : group h x % 64 = j
      · simp [(eq.mpr ⟨rfl, same⟩), same]
      · have ne : 64 * group (h+1) x + j ≠ group h x := fun e => same (eq.mp e).2
        simp [ne, same]
    · simp [word, Id.weight_bit, small, show group h x % 64 ≠ j by omega]

structure Image where
  data : Std.TreeMap (Nat × Nat) Nat := {}
  deriving Repr

namespace Image

def read (a : Image) (h g : Nat) := a.data.getD (h,g) 0

def write (a : Image) (h g w : Nat) : Image := ⟨a.data.insert (h,g) w⟩

theorem read_write (a : Image) (h g w i j : Nat) :
    (a.write h g w).read i j = if i = h ∧ j = g then w else a.read i j := by
  unfold read write
  rw [Std.TreeMap.getD_insert]
  by_cases eq : (h,g) = (i,j)
  · cases eq; simp
  · have diff : ¬(i = h ∧ j = g) := fun same => eq (Prod.ext same.1.symm same.2.symm)
    rw [if_neg diff, if_neg (by simpa using eq)]

def Valid (a : Image) (n : Nat) (m : Mark) := ∀ h, h < n → ∀ g, a.read h g = word m h g

theorem blank (n : Nat) : Valid {} n (marked []) := by
  intro h _ g
  change 0 = _
  apply Nat.eq_of_testBit_eq
  simp [word, Id.weight_bit, marked]

/-- The recursive call handles lower layers first. The carry indicates
whether the next layer must be updated. -/
def propagate (a : Image) (set : Bool) (x : Nat) : Nat → Image × Bool
  | 0 => (a, true)
  | h+1 =>
    let (lower, carry) := a.propagate set x h
    if carry then
      let pos := group (h+1) x
      let old := lower.read h pos
      let new := edit set old (group h x % 64)
      (lower.write h pos new, (if set then old else new) == 0)
    else (lower, false)

def change (a : Image) (width : Nat) (set : Bool) (x : Nat) :=
  (a.propagate set x (depth width)).1

variable {a : Image} {n width : Nat}

/-- The inline layer-zero edit is the entire update when the old word
on set or the new word on reset is nonzero, at any positive depth. -/
theorem stop_first (a : Image) (set : Bool) (x k : Nat) :
    let old := a.read 0 (x / 64)
    let new := edit set old (x % 64)
    (if set then old else new) ≠ 0 →
      a.propagate set x (k+1) = (a.write 0 (x / 64) new, false) := by
  intro old new stop
  induction k with
  | zero =>
    simp only [propagate, if_true, group_next, group_zero]
    exact congrArg (Prod.mk (a.write 0 (x / 64) new)) (beq_eq_false_iff_ne.mpr stop)
  | succ _ ih =>
    rw [propagate, ih]
    rfl

/-- After k layers the lower prefix is correct, the carry is exact,
and every higher layer still has its original contents. -/
theorem propagate_ok (valid : a.Valid n m) (set : Bool) (x k : Nat) (le : k ≤ n) :
    let out := a.propagate set x k
    out.1.Valid k (alter set m x) ∧ out.2 = reaches set m x k ∧
      ∀ i, k ≤ i → ∀ j, out.1.read i j = a.read i j := by
  induction k with
  | zero => exact ⟨fun _ lt => absurd lt (Nat.not_lt_zero _), rfl, fun _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨low, carry, high⟩ := ih (by omega)
    have curr (j : Nat) : (a.propagate set x k).1.read k j = word m k j :=
      (high k (Nat.le_refl _) j).trans (valid k le j)
    simp only [propagate, carry]
    cases go : reaches set m x k with
    | false =>
      simp only [Bool.false_eq_true, if_false]
      refine ⟨?_, by simp only [reaches, go, Bool.false_and], fun i hi => high i (by omega)⟩
      intro i hi j
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | earlier
      · simp only [curr, word_alter, go, Bool.false_eq_true, and_false, if_false]
      exact low i earlier j
    | true =>
      simp only [if_true, curr]
      refine ⟨?_, ?_, ?_⟩
      · intro i hi j
        rw [read_write]
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | earlier
        · simp only [curr, word_alter, go, true_and, and_true]
          split
          next eq => rw [eq]
          · rfl
        rw [if_neg (by omega)]
        exact low i earlier j
      · simp only [reaches, go, stop_edit, Bool.true_and]
      · intro i hi j
        rw [read_write, if_neg (by omega)]
        exact high i (by omega) j

theorem change_ok (valid : a.Valid (depth width) m) (set : Bool) (x : Nat) :
    (a.change width set x).Valid (depth width) (alter set m x) :=
  (propagate_ok valid set x _ (Nat.le_refl _)).1

end Image
end Mazesoba.Storage.Bitmap
