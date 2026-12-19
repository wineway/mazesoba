import Mazesoba.Storage.BitmapLayout
import Mazesoba.Storage.Visit

/-! Best, successor and ordered traversal read the words written by
propagation. Each call is justified by the stored word invariant. -/

namespace Mazesoba.Storage.Bitmap.Image

def descend (a : Image) (d : Side) : Nat → Nat → Option Nat
  | 0, pos => some pos
  | h+1, pos =>
    let w := a.read h pos
    if w = 0 then none
    else descend a d h (64*pos + extreme d w)

def best (a : Image) (d : Side) (width : Nat) :=
  if width = 0 then none else a.descend d (depth width) 0

def ascend (a : Image) (d : Side) (x h : Nat) : Nat → Option Nat
  | 0 => none
  | fuel+1 =>
    let pos := group (h+1) x
    if a.read h pos = 0 then ascend a d x (h+1) fuel
    else a.descend d (h+1) pos

def pop (a : Image) (d : Side) (width x : Nat) := a.ascend d x 0 (depth width)

variable {a : Image} {xs : List Nat} {m : Mark} {n width : Nat}

theorem descend_ok (v : a.Valid n m) (d : Side) (h pos : Nat) (le : h ≤ n) :
    a.descend d h pos = Bitmap.descend d m h pos := by
  induction h generalizing pos with
  | zero => rfl
  | succ h ih =>
    rw [descend, Bitmap.descend, v h le]
    simp only [ih _ (by omega)]

theorem best_ok (v : a.Valid (depth width) (marked xs)) (d : Side) :
    a.best d width = Bitmap.best d width xs := by
  rw [best, Bitmap.best, descend_ok v d _ _ (Nat.le_refl _)]

theorem ascend_ok (v : a.Valid n m) (d : Side) (x h k : Nat) (le : h+k ≤ n) :
    a.ascend d x h k = Bitmap.ascend d m x h k := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    rw [ascend, Bitmap.ascend, v h (by omega)]
    simp only [ih (h+1) (by omega), descend_ok v d (h+1) _ (by omega)]

theorem pop_ok (v : a.Valid (depth width) (marked xs)) (d : Side) (x : Nat) :
    a.pop d width x = Bitmap.pop d width x xs :=
  ascend_ok v _ _ _ _ (Nat.le_of_eq (Nat.zero_add _))

def visit (a : Image) (d : Side) : Nat → Nat → List Nat
  | 0, _ => []
  | h+1, pos =>
    let w := a.read h pos
    if w = 0 then [] else
      (lanes d).flatMap fun i =>
        if w.testBit i then
          if h = 0 then [64*pos+i] else visit a d h (64*pos+i)
        else []

private theorem no_visit (d : Side) (k i : Nat) (no : marked xs k i = false) :
    Bitmap.visit d (marked xs) k i = [] := by cases k <;> simp [Bitmap.visit, no]

private theorem visit_layer (v : a.Valid n (marked xs)) (d : Side) (h pos : Nat)
    (le : h+1 ≤ n) :
    a.visit d (h+1) pos = Bitmap.visit d (marked xs) (h+1) pos := by
  rw [visit, Bitmap.visit, v _ le]
  by_cases empty : word (marked xs) h pos = 0
  · rw [if_pos empty, if_neg (fun present => (summary xs h pos).mp present empty)]
  rw [if_neg empty, if_pos ((summary ..).mpr empty)]
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro i mem
  have bound : i < 64 := by cases d <;> simpa [lanes] using mem
  simp only [word_bit, bound, true_and]
  split
  next hit =>
    cases h with
    | zero => simp [Bitmap.visit, hit]
    | succ j =>
      rw [if_neg (Nat.succ_ne_zero _)]
      exact visit_layer v d j _ (by omega)
  next miss => exact (no_visit _ _ _ (Bool.eq_false_iff.mpr miss)).symm
termination_by h

theorem visit_ok (v : a.Valid (depth width) (marked xs)) (d : Side)
    (bound : ∀ x ∈ xs, x < width) :
    a.visit d (depth width) 0 = Bitmap.visit d (marked xs) (depth width) 0 := by
  cases h : depth width with
  | zero =>
    have zero : width = 0 := by
      unfold depth at h
      repeat' split at h
      all_goals omega
    have empty : xs = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx =>
      Nat.not_lt_zero _ (zero ▸ bound x hx)
    rw [empty]; rfl
  | succ k => exact visit_layer v d k _ (Nat.le_of_eq h.symm)

end Mazesoba.Storage.Bitmap.Image
