import Mazesoba.Storage.Bitmap

/-! The successor of a removed extremum is in the first occupied word
on its path, including when several summary layers become empty. -/

namespace Mazesoba.Storage

def ahead (d : Side) (a b : Nat) := if d = .buy then b ≤ a else a ≤ b

theorem ahead_trans {d : Side} {a b c : Nat} (ab : ahead d a b) (bc : ahead d b c) :
    ahead d a c := by cases d <;> simp [ahead] at * <;> omega

namespace Bitmap

def lane (d : Side) (j : Nat) := if d = .buy then 63-j else j
def extreme (d : Side) (w : Nat) := lane d (Node.ctz 64 (fun j => w.testBit (lane d j)))

def descend (d : Side) (m : Mark) : Nat → Nat → Option Nat
  | 0, pos => some pos
  | h+1, pos =>
    let w := word m h pos
    if w = 0 then none
    else descend d m h (64*pos + extreme d w)

def best (d : Side) (width : Nat) (xs : List Nat) :=
  if width = 0 then none else descend d (marked xs) (depth width) 0

def ascend (d : Side) (m : Mark) (x h : Nat) : Nat → Option Nat
  | 0 => none
  | fuel+1 =>
    let pos := group (h+1) x
    if word m h pos = 0 then ascend d m x (h+1) fuel
    else descend d m (h+1) pos

def pop (d : Side) (width x : Nat) (remaining : List Nat) :=
  ascend d (marked remaining) x 0 (depth width)

variable {d : Side} {xs : List Nat} {x y h width : Nat}

def First (d : Side) (xs : List Nat) (x : Nat) :=
  x ∈ xs ∧ ∀ y ∈ xs, ahead d x y

theorem extreme_ok (first : First d xs x) (h : Nat) :
    let pos := group (h+1) x
    extreme d (word (marked xs) h pos) = group h x % 64 := by
  let bit := group h x % 64
  have live : bit < 64 := Nat.mod_lt _ (by decide)
  have restore : lane d (lane d bit) = bit := by unfold lane; split <;> omega
  have lt : lane d bit < 64 := by unfold lane; split <;> omega
  let pos := group (h+1) x
  let mask := word (marked xs) h pos
  have firstBit : Node.ctz 64 (fun j => mask.testBit (lane d j)) = lane d bit := by
    apply Node.ctz_first lt
    · dsimp only
      rw [restore]
      exact (word_bit _ _ _ _).mpr ⟨live, occupied.mpr ⟨x, first.1, (parent h x).symm⟩⟩
    · intro j prev
      apply Bool.eq_false_iff.mpr
      intro earlier
      obtain ⟨_, hit⟩ := (word_bit _ _ _ _).mp earlier
      obtain ⟨y, mem, eq⟩ := occupied.mp hit
      have order := first.2 y mem
      have splitAt : 64 * pos + bit = group h x := parent h x
      unfold ahead at order
      unfold lane at prev eq
      split at order
      next buy =>
        have := monotone h order
        rw [if_pos buy] at prev eq
        omega
      next sell =>
        have := monotone h order
        rw [if_neg sell] at prev eq
        omega
  change lane d (Node.ctz 64 (fun j => mask.testBit (lane d j))) = bit
  rw [firstBit, restore]

theorem descend_ok (first : First d xs x) (h : Nat) :
    descend d (marked xs) h (group h x) = some x := by
  induction h with
  | zero => simp [descend]
  | succ h ih =>
    have ne := (summary xs h (group (h+1) x)).mp (occupied.mpr ⟨x, first.1, rfl⟩)
    rw [descend, if_neg ne, extreme_ok first, parent, ih]

theorem empty_word (h g : Nat) : word (marked []) h g = 0 := by
  have := summary [] h g
  simp [marked] at this
  exact this

theorem top_group (bound : x < width) (fit : width ≤ sentinel) : group (depth width) x = 0 :=
  Nat.div_eq_of_lt (Nat.lt_of_lt_of_le bound (depth_bounds fit).2.1)

theorem best_ok (fit : width ≤ sentinel) (bound : ∀ y ∈ xs, y < width)
    (sorted : xs.Pairwise (ahead d)) : best d width xs = xs.head? := by
  cases xs with
  | nil =>
    rw [best]
    split
    · rfl
    next ne =>
      have pos := ((depth_bounds fit).2.2 (Nat.pos_of_ne_zero ne)).1
      cases eq : depth width with
      | zero => omega
      | succ h => simp [descend, empty_word]
  | cons a rest =>
    have lt := bound a (by simp)
    have first : First d (a::rest) a := by
      refine ⟨by simp, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | mem
      · simp [ahead]
      exact (List.pairwise_cons.mp sorted).1 _ mem
    have one := descend_ok first (depth width)
    rw [top_group lt fit] at one
    rw [best, if_neg (by omega)]
    exact one

theorem between {z : Nat} (a : ahead d x y) (b : ahead d y z)
    (eq : group h z = group h x) : group h y = group h x := by
  unfold ahead at a b
  split at a <;> rename_i he
  · rw [if_pos he] at b
    exact Nat.le_antisymm (monotone h a) (eq ▸ monotone h b)
  · rw [if_neg he] at b
    exact Nat.le_antisymm (Nat.le_trans (monotone h b) (Nat.le_of_eq eq)) (monotone h a)

theorem ascend_ok (fit : width ≤ sentinel) (old : x < width) (live : y < width)
    (first : First d xs y) (prior : ahead d x y) (h fuel : Nat)
    (left : h + fuel = depth width) (low : 0 < fuel) :
    ascend d (marked xs) x h fuel = some y := by
  induction fuel generalizing h with
  | zero => omega
  | succ k ih =>
    rw [ascend]
    split
    next empty =>
      have more : 0 < k := by
        by_cases last : k = 0
        · have top : h+1 = depth width := by omega
          have same : group (h+1) y = group (h+1) x := by
            rw [top, top_group old fit, top_group live fit]
          exact False.elim ((summary xs h _).mp (occupied.mpr ⟨y, first.1, same⟩) empty)
        omega
      exact ih (h+1) (by omega) more
    next found =>
      obtain ⟨z, mem, eq⟩ := occupied.mp ((summary xs h _).mpr found)
      rw [← between prior (first.2 _ mem) eq]
      exact descend_ok first _

theorem ascend_empty (d : Side) (x h fuel : Nat) :
    ascend d (marked []) x h fuel = none := by
  induction fuel generalizing h with
  | zero => rfl
  | succ k ih => simp [ascend, empty_word, ih]

theorem pop_ok (fit : width ≤ sentinel) (bound : ∀ y ∈ x :: xs, y < width)
    (sorted : (x :: xs).Pairwise (ahead d)) :
    pop d width x xs = best d width xs ∧ pop d width x xs = xs.head? := by
  obtain ⟨prior, order⟩ := List.pairwise_cons.mp sorted
  have fresh := best_ok fit (xs := xs) (fun y hy => bound y (by simp [hy])) order
  rw [fresh, and_self]
  cases xs with
  | nil => exact ascend_empty ..
  | cons y ys =>
    have old := bound x (by simp)
    have first : First d (y :: ys) y := by
      refine ⟨List.mem_cons_self, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | m
      · simp [ahead]
      exact (List.pairwise_cons.mp order).1 z m
    exact ascend_ok fit old (bound y (by simp)) first (prior y (by simp)) _ _
      (Nat.zero_add _) ((depth_bounds fit).2.2 (by omega)).1

end Bitmap
end Mazesoba.Storage
