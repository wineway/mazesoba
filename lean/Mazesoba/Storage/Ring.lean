import Mazesoba.Storage.Common

/-! Circular probing. Ranks start at zero at the home bucket, including
when the shortest linear description of the path crosses bucket zero. -/

namespace Mazesoba.Storage

def mixBits (input : BitVec 64) : BitVec 64 :=
  let a := input ^^^ (input >>> 32)
  let b := a + (a <<< 11)
  let c := b ^^^ (b >>> 15)
  let d := c + (c <<< 7)
  let e := d ^^^ (d >>> 12)
  e ^^^ (e >>> 5)

def mixId (id : Nat) := (mixBits (BitVec.ofNat 64 id)).toNat

private theorem ceil_bounds (n k p : Nat) (hp : 0 < p) (hk : p ≤ 2^k)
    (pow : Nat.isPowerOfTwo p) (hn : n ≤ 2^k) :
    n ≤ Nat.nextPowerOfTwo.go n p hp ∧ Nat.nextPowerOfTwo.go n p hp ≤ 2^k := by
  rw [Nat.nextPowerOfTwo.go]
  split
  next lt =>
    have smaller : p*2 ≤ 2^k := by
      obtain ⟨j, rfl⟩ := pow
      rw [← Nat.pow_succ, Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
      apply Classical.byContradiction
      intro he
      have rev := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ j by omega)
      omega
    exact ceil_bounds n k (p*2) (by omega) smaller (by
      obtain ⟨j, rfl⟩ := pow
      exact ⟨j+1, (Nat.pow_succ _ _).symm⟩) hn
  · exact ⟨by omega, hk⟩
termination_by n - p
decreasing_by apply Nat.nextPowerOfTwo_dec <;> assumption

theorem bit_ceil {n k : Nat} (h : n ≤ 2^k) :
    n ≤ n.nextPowerOfTwo ∧ n.nextPowerOfTwo ≤ 2^k :=
  ceil_bounds n k 1 (by decide) (Nat.pow_pos (by decide)) Nat.isPowerOfTwo_one h

namespace Ring

def pos (n start offset : Nat) :=
  if start + offset < n then start + offset else start + offset - n

def rank (n start p : Nat) := if start ≤ p then p - start else n - start + p

variable {n a b c i j : Nat}

theorem rank_lt (ha : a < n) (hb : b < n) : rank n a b < n := by
  unfold rank
  split <;> omega

theorem pos_lt (ha : a < n) (hi : i < n) : pos n a i < n := by
  unfold pos
  split <;> omega

theorem rank_pos (ha : a < n) (hi : i < n) : rank n a (pos n a i) = i := by
  unfold rank pos
  split <;> repeat' split
  all_goals omega

theorem pos_rank (ha : a < n) (hb : b < n) : pos n a (rank n a b) = b := by
  unfold rank pos
  split <;> repeat' split
  all_goals omega

theorem rank_inj (ha : a < n) (hb : b < n) (hc : c < n) :
    rank n a b = rank n a c ↔ b = c :=
  ⟨fun eq => by rw [← pos_rank ha hb, eq, pos_rank ha hc], congrArg _⟩

theorem step (ha : a < n) (hb : b < n) :
    rank n a ((b + 1) % n) = rank n a b + 1 ∨ (b + 1) % n = a := by
  by_cases lt : b+1 < n
  · rw [Nat.mod_eq_of_lt lt]
    unfold rank
    split <;> repeat' split
    all_goals omega
  · rw [show b + 1 = n by omega, Nat.mod_self]
    unfold rank
    split <;> repeat' split
    all_goals omega

/-- Change the cut of the ring. A probe path with an empty bucket at
the cut can be compared with ordinary inequalities on ranks. -/
theorem rotate (ha : a < n) (hb : b < n) (hc : c < n) :
    rank n (rank n a b) (rank n a c) = rank n b c := by
  unfold rank
  split <;> repeat' split
  all_goals omega

theorem pos_mask {k : Nat} (ha : a < 2^k) (hi : i < 2^k) :
    pos (2^k) a i = (a+i) &&& (2^k - 1) := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  unfold pos
  split
  next h => exact (Nat.mod_eq_of_lt h).symm
  next h =>
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt h), Nat.mod_eq_of_lt (by omega)]

theorem rank_mask {k : Nat} (ha : a < 2^k) (hb : b < 2^k) :
    rank (2^k) a b = (2^k + b - a) &&& (2^k - 1) := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  unfold rank
  split
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

end Ring

namespace IdPolicy

def lanes : IdPolicy → Nat
  | .linear => 1
  | .grouped _ => 12

def groups (p : IdPolicy) (n : Nat) : Nat := ((2*n+p.lanes-1)/p.lanes).nextPowerOfTwo

theorem pow (p : IdPolicy) (n : Nat) : (p.groups n).isPowerOfTwo :=
  Nat.isPowerOfTwo_nextPowerOfTwo _

theorem positive (p : IdPolicy) (n : Nat) : 0 < p.groups n :=
  Nat.pos_of_isPowerOfTwo (p.pow n)

theorem sizes (p : IdPolicy) {n : Nat} (hn : n < 2^32) :
    2*n ≤ p.groups n * p.lanes ∧
    p.groups n ≤ (if p = .linear then 2^33 else 2^30) := by
  cases p with
  | linear =>
    simp only [groups, lanes, Nat.add_sub_cancel, Nat.div_one, Nat.mul_one, if_true]
    exact bit_ceil (by omega)
  | grouped maker =>
    simp only [groups, lanes, reduceCtorEq, if_false]
    have b := bit_ceil (k := 30) (n := (2*n+12-1)/12) (by omega)
    omega

def home (p : IdPolicy) (n id : Nat) := mixId id % p.groups n

theorem home_lt (p : IdPolicy) (n id : Nat) : p.home n id < p.groups n :=
  Nat.mod_lt _ (p.positive n)

/-- The tag suffices only if the bucket mask fits in 32 bits. -/
def savedHome (p : IdPolicy) (n id : Nat) :=
  let g := p.groups n
  (if g - 1 > sentinel then mixId id else mixId id % 2^32) % g

theorem saved_home (p : IdPolicy) (n id : Nat) : p.savedHome n id = p.home n id := by
  unfold savedHome home
  dsimp only
  split
  · rfl
  next small =>
    apply Nat.mod_mod_of_dvd
    obtain ⟨k, hk⟩ := p.pow n
    rw [hk]
    apply Nat.pow_dvd_pow
    rw [← Nat.pow_le_pow_iff_right (by decide : 1 < 2)]
    unfold sentinel at small
    omega

theorem grouped_home (m : Maker) {n : Nat} (hn : n < 2^32) (id : Nat) :
    (mixId id % 2^32) % (grouped m).groups n = (grouped m).home n id := by
  have h := ((grouped m).sizes hn).2
  simp at h
  rw [← saved_home]
  simp [savedHome, if_neg (show ¬ (grouped m).groups n - 1 > sentinel by
    unfold sentinel; omega)]

end IdPolicy
end Mazesoba.Storage
