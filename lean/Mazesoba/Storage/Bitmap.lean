import Mazesoba.Storage.Tags

/-! A layer maps word and bit coordinates to occupancy. The sparse support
can be kept in any order. Repeated set and reset are modeled by the actual
propagation condition on the old or the cleared word. -/

namespace Mazesoba.Storage.Bitmap

def group (h x : Nat) := x / 64^h
def Mark := Nat → Nat → Bool

def marked (xs : List Nat) : Mark :=
  fun h i => xs.any fun x => group h x == i

def word (m : Mark) (h g : Nat) := Id.weights (fun i => m h (64*g+i)) 64

variable {xs : List Nat} {x y i h g : Nat}

@[simp] theorem group_zero (x : Nat) : group 0 x = x := by simp [group]

theorem group_next (h x : Nat) : group (h+1) x = group h x / 64 := by
  rw [group, Nat.pow_succ, group, Nat.div_div_eq_div_mul]

theorem parent (h x : Nat) : 64 * group (h+1) x + group h x % 64 = group h x := by
  rw [group_next, Nat.div_add_mod]

theorem monotone (h : Nat) (le : x ≤ y) : group h x ≤ group h y := by
  rw [group, group, Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))]
  exact Nat.le_trans (Nat.div_mul_le_self ..) le

theorem occupied : marked xs h i = true ↔ ∃ x ∈ xs, group h x = i := by
  simp [marked]

theorem word_fits (m : Mark) (h g : Nat) : word m h g < 2^64 := Id.weights_fit ..

theorem word_bit (m : Mark) (h g j : Nat) :
    (word m h g).testBit j = true ↔ j < 64 ∧ m h (64*g+j) = true := by
  simp [word, Id.weight_bit]

theorem summary (xs : List Nat) (h g : Nat) :
    marked xs (h+1) g = true ↔ word (marked xs) h g ≠ 0 := by
  rw [occupied]
  constructor
  · rintro ⟨x, mem, rfl⟩ eq
    have bit := (word_bit (marked xs) h (group (h+1) x) (group h x % 64)).mpr
      ⟨Nat.mod_lt _ (by decide), occupied.mpr ⟨x, mem, (parent h x).symm⟩⟩
    simp [eq] at bit
  · intro ne
    apply Classical.byContradiction
    intro empty
    apply ne
    apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    rw [word_bit, occupied]
    simp only [Nat.zero_testBit, Bool.false_eq_true, iff_false]
    rintro ⟨lt, x, mem, eq⟩
    apply empty
    exact ⟨x, mem, by rw [group_next, eq]; omega⟩

theorem valid_parent (mx : marked xs h (group h x)) :
    marked xs (h+1) (group (h+1) x) := by
  obtain ⟨y, hy, eq⟩ := occupied.mp mx
  exact occupied.mpr ⟨y, hy, by rw [group_next, group_next, eq]⟩

theorem same_support {ys : List Nat} (mem : ∀ k, k ∈ xs ↔ k ∈ ys) : marked xs = marked ys := by
  funext h i
  apply Bool.eq_iff_iff.mpr
  simp only [occupied, mem]

/-- For set, stop at an already nonempty word. For reset, stop as soon
as a word retains another bit after clearing the current one. -/
def stopWord (set : Bool) (m : Mark) (x h : Nat) :=
  if set then word m h (group (h+1) x)
  else Id.weights (fun j =>
    let bit := 64 * group (h+1) x + j
    m h bit && bit != group h x) 64

def reaches (set : Bool) (m : Mark) (x : Nat) : Nat → Bool
  | 0 => true
  | h+1 => reaches set m x h && stopWord set m x h == 0

def alter (set : Bool) (m : Mark) (x : Nat) : Mark :=
  fun h i => if i = group h x ∧ reaches set m x h then set else m h i

def prior (set : Bool) (x : Nat) (xs : List Nat) := if set then xs else x::xs

private theorem stop_eq (set : Bool) (free : marked xs h (group h x) = false) :
    stopWord set (marked (prior set x xs)) x h = word (marked xs) h (group (h+1) x) := by
  cases set with
  | true => rfl
  | false =>
    simp only [stopWord, prior, Bool.false_eq_true, if_false, word]
    congr 1
    funext j
    let i := 64 * group (h+1) x + j
    change (marked (x::xs) h i && i != group h x) = marked xs h i
    by_cases eq : i = group h x
    · rw [eq, free]; simp
    · apply Bool.eq_iff_iff.mpr
      simp [marked, eq, Ne.symm eq]

theorem reaches_iff (set : Bool) (fresh : x ∉ xs) (h : Nat) :
    reaches set (marked (prior set x xs)) x h = true ↔ marked xs h (group h x) = false := by
  induction h with
  | zero => simp [reaches, ← Bool.not_eq_true, occupied, fresh]
  | succ h ih =>
    rw [reaches, Bool.and_eq_true, ih]
    by_cases free : marked xs h (group h x) = false
    · rw [and_iff_right free, stop_eq set free, beq_iff_eq]
      have := summary xs h (group (h+1) x)
      simp [← Bool.not_eq_true, this]
    · have pos := valid_parent (show marked xs h (group h x) = true by simpa using free)
      simp [free, pos]

theorem alter_ok (set : Bool) (fresh : x ∉ xs) :
    alter set (marked (prior set x xs)) x = marked (prior (!set) x xs) := by
  funext h i
  simp only [alter, reaches_iff set fresh]
  by_cases eq : i = group h x
  · subst i
    cases set <;> cases val : marked xs h (group h x) <;>
      simp [prior, val, show marked (x::xs) h (group h x) = true from
        occupied.mpr ⟨x, by simp, rfl⟩]
  · cases set <;> simp [eq, prior, marked, Ne.symm eq]

/-- At most six words are visited on the path of any bit. -/
def depth (width : Nat) :=
  if width = 0 then 0 else if width ≤ 64 then 1 else if width ≤ 64^2 then 2
  else if width ≤ 64^3 then 3 else if width ≤ 64^4 then 4 else if width ≤ 64^5 then 5 else 6

theorem depth_bounds {width : Nat} (fit : width ≤ sentinel) :
    depth width ≤ 6 ∧ width ≤ 64^(depth width) ∧
      (0 < width → 0 < depth width ∧ (1 < depth width → 64^(depth width-1) < width)) := by
  unfold sentinel at fit
  unfold depth
  split <;> repeat' split
  all_goals simp <;> omega

end Mazesoba.Storage.Bitmap
