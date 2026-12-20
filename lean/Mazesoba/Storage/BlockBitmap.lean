import Mazesoba.Storage.BlockMask

/-! The array of free masks is sparse in the executable model. Only masks
below the high-water mark are read. The bitmap contains precisely the
nonempty blocks with free lanes, in increasing block order. -/

namespace Mazesoba.Storage.Blocks

open Bitmap

structure Arena where
  unused : Nat := 0
  free : Std.TreeMap Nat Nat := {}
  empty : List Nat := []
  bits : Bitmap.Image := {}
  deriving Repr

namespace Arena

def mask (a : Arena) (i : Nat) := a.free.getD i 0

/-- Proof-only support. Selection in the executable path descends stored words. -/
def support (a : Arena) (s : Nat) :=
  (List.range a.unused).filter fun i => a.mask i != 0 && a.mask i != valid s i

def Tracks (a : Arena) (s : Nat) :=
  a.bits.Valid (depth (width s)) (marked (a.support s))

variable {a : Arena} {s i j w top : Nat} {was now : Bool} {stack : List Nat}

theorem mem_support : i ∈ a.support s ↔
    i < a.unused ∧ a.mask i ≠ 0 ∧ a.mask i ≠ valid s i := by
  simp [support]

theorem Tracks.best (t : a.Tracks s) (fit : s ≤ sentinel) (bound : a.unused ≤ width s) :
    a.bits.best .sell (width s) = (a.support s).head? := by
  rw [Bitmap.Image.best_ok t]
  refine Bitmap.best_ok (width_fits fit)
    (fun _ mem => Nat.lt_of_lt_of_le (mem_support.mp mem).1 bound) ?_
  exact List.Pairwise.filter _ (List.pairwise_lt_range.imp fun lt => Nat.le_of_lt lt)

private theorem changed {old new : List Nat} {img : Bitmap.Image} {n : Nat}
    (t : img.Valid (depth n) (marked old)) (before : i ∈ old ↔ was = true)
    (after : i ∈ new ↔ now = true) (same : ∀ j, j ≠ i → (j ∈ old ↔ j ∈ new)) :
    (if was = now then img else img.change n now i).Valid (depth n) (marked new) := by
  let rest := old.filter (· != i)
  have fresh : i ∉ rest := by simp [rest]
  by_cases eq : was = now
  · have h : marked new = marked old := by
      apply same_support
      intro j
      by_cases hit : j = i
      · rw [hit, before, after, eq]
      exact (same _ hit).symm
    rwa [if_pos eq, h]
  have prev : marked old = marked (prior now i rest) := by
    apply same_support
    intro j
    by_cases hit : j = i
    · rw [hit, before]; cases was <;> cases now <;> simp_all [prior]
    · cases now <;> simp [prior, rest, hit]
  have post : marked new = marked (prior (!now) i rest) := by
    apply same_support
    intro j
    by_cases hit : j = i
    · rw [hit, after]; cases now <;> simp [prior, fresh]
    · rw [← same j hit]; cases now <;> simp [prior, rest, hit]
  rw [prev] at t
  rw [if_neg eq, post, ← alter_ok now fresh]
  exact Image.change_ok t _ _

/-- Only a change in partial occupancy propagates to the bitmap. -/
def write (a : Arena) (s i w top : Nat) (stack : List Nat) (was now : Bool) : Arena :=
  ⟨top, a.free.insert i w, stack,
    if was = now then a.bits else a.bits.change (width s) now i⟩

@[simp] theorem mask_write (a : Arena) (s i w top : Nat) (stack : List Nat)
    (was now : Bool) (j : Nat) :
    (a.write s i w top stack was now).mask j = if j = i then w else a.mask j := by
  simp only [mask, write, Std.TreeMap.getD_insert]
  by_cases eq : j = i <;> simp [eq, Ne.symm]

theorem Tracks.write (t : a.Tracks s) (lo : i ≤ a.unused) (hi : top = max a.unused (i+1))
    (before : i ∈ a.support s ↔ was = true) (after : w ≠ 0 ∧ w ≠ valid s i ↔ now = true)
    (stack : List Nat) : (a.write s i w top stack was now).Tracks s := by
  have opened : i < top := by omega
  refine changed t before ?_ ?_
  · rw [mem_support, mask_write, if_pos rfl]
    exact (and_iff_right opened).trans after
  · intro j ne
    rw [mem_support, mem_support, mask_write, if_neg ne]
    apply and_congr_left'
    change j < a.unused ↔ j < top
    omega

end Arena
end Mazesoba.Storage.Blocks
