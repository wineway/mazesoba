import Mazesoba.Storage.Rank

/-! The mask is a function on bit positions. A vector comparison reads its
eight lanes before OR-ing its result at the physical block offset. -/

namespace Mazesoba.Storage.Node

def starts (cap : Nat) := ((List.range (cap - 8)).filter (fun i => i%8 == 0)) ++ [cap-8]

def block (q : Nat) (key : Nat → Nat) (i offset : Nat) :=
  decide (offset ≤ i ∧ i < offset + 8 ∧ q ≤ key (offset + (i - offset)))

def stopMask (cap q : Nat) (xs : List Nat) (stale : Nat → Nat) (i : Nat) :=
  i == xs.length || (starts cap).any (block q (read xs stale) i)

def ctz : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n+1, bits => if bits 0 then 0 else 1 + ctz n (bits ∘ Nat.succ)

theorem ctz_first {n i : Nat} {bits : Nat → Bool}
    (lt : i < n) (hit : bits i) (earlier : ∀ j, j < i → bits j = false) :
    ctz n bits = i := by
  induction n generalizing i bits with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [ctz, hit]
    | succ i =>
      rw [ctz, if_neg (by simp [earlier 0 (by omega)])]
      rw [ih (bits := bits ∘ Nat.succ) (i := i) (by omega) hit (fun j hj => earlier _ (Nat.succ_lt_succ hj)), Nat.add_comm]

variable {cap i j q : Nat} {xs : List Nat}

theorem load_safe (lo : 8 ≤ cap) {off : Nat} (beg : off ∈ starts cap) : off + 8 ≤ cap := by
  simp only [starts, List.mem_append, List.mem_filter, List.mem_range, List.mem_singleton] at beg
  omega

theorem covers (hi : i < cap) : ∃ off ∈ starts cap, off ≤ i ∧ i < off + 8 := by
  by_cases last : cap-8 ≤ i
  · exact ⟨cap-8, by simp [starts], last, by omega⟩
  · refine ⟨i/8*8, ?_, by omega, by omega⟩
    simp only [starts, List.mem_append, List.mem_filter, List.mem_range, beq_iff_eq]
    exact Or.inl ⟨by omega, by omega⟩

theorem stop_bit (fit : xs.length ≤ cap) (stale : Nat → Nat) (q : Nat) (hi : i < xs.length) :
    stopMask cap q xs stale i = decide (q ≤ xs[i]) := by
  apply Bool.eq_iff_iff.mpr
  simp only [stopMask, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, block, decide_eq_true_eq]
  constructor
  · rintro (eq | ⟨off, _, lo, _, le⟩)
    · omega
    rwa [Nat.add_sub_of_le lo, read_live stale hi] at le
  · intro le
    obtain ⟨off, mem, lo, lt⟩ := covers (Nat.lt_of_lt_of_le hi fit)
    exact .inr ⟨off, mem, lo, lt, by rwa [Nat.add_sub_of_le lo, read_live stale hi]⟩

def avx512 (cap q : Nat) (xs : List Nat) (stale : Nat → Nat) :=
  ctz 64 (stopMask cap q xs stale)

theorem avx512_rank (fit : xs.length ≤ cap) (hi : cap < 64) (sorted : Sorted xs)
    (q : Nat) (stale : Nat → Nat) : avx512 cap q xs stale = rank q xs := by
  have bound := rank_le q xs
  apply ctz_first (by omega)
  · rcases Nat.eq_or_lt_of_le bound with eq | lt
    · simp [stopMask, eq]
    rw [stop_bit fit stale q lt, decide_eq_true_eq]
    exact Nat.le_of_not_gt (fun less => (Nat.lt_irrefl _) ((rank_iff sorted q lt).mpr less))
  · intro i lt
    have live := Nat.lt_of_lt_of_le lt bound
    rw [stop_bit fit stale q live]
    exact decide_eq_false (Nat.not_le_of_gt ((rank_iff sorted q live).mp lt))

/-- Signed interpretation after XOR with the unsigned high bit. -/
def biased (x : Nat) : Int :=
  let y : Nat := x ^^^ 2^63
  if y < 2^63 then (y : Int) else (y : Int) - 2^64

theorem bias_value {x : Nat} (hx : x < 2^64) : biased x = (x : Int) - 2^63 := by
  have low : (x ^^^ 2^63) % 2^63 = x % 2^63 := by
    rw [Nat.xor_mod_two_pow, Nat.mod_self, Nat.xor_zero]
  have high : (x ^^^ 2^63) / 2^63 = x/2^63 ^^^ 1 := by
    rw [Nat.xor_div_two_pow, Nat.div_self (Nat.pow_pos (by decide))]
  simp only [biased]
  by_cases lo : x/2^63 = 0
  · rw [lo, Nat.zero_xor] at high
    split <;> omega
  · rw [show x/2^63 = 1 by omega, Nat.xor_self] at high
    split <;> omega

theorem sign_flip {x y : Nat} (hx : x < 2^64) (hy : y < 2^64) :
    biased x < biased y ↔ x < y := by rw [bias_value hx, bias_value hy]; omega

def base (i : Nat) := i/8*8
def offset (cap i : Nat) := min (base i) (cap - 8)

def packed (cap i : Nat) :=
  let l := i - offset cap i
  base i + 2 * (l%4) + l/4

/-- movemask after blending the two comparison vectors in alternating
32-bit halves. Even bits read lanes 0-3 and odd bits read lanes 4-7. -/
def source (cap b : Nat) := offset cap b + b%8/2 + 4*(b%2)

theorem lane_bounds (lo : 8 ≤ cap) (hi : i < cap) :
    offset cap i ≤ i ∧ i < offset cap i + 8 ∧ offset cap i + 8 ≤ cap := by
  unfold offset base
  omega

private theorem shuffle (l : Nat) (lt : l < 8) :
    2*(l%4)+l/4 < 8 ∧ (2*(l%4)+l/4)/2 + 4*((2*(l%4)+l/4)%2) = l := by omega

theorem packed_lane (lo : 8 ≤ cap) (hi : i < cap) :
    source cap (packed cap i) = i ∧ packed cap i < base i + 8 := by
  obtain ⟨le, upper, _⟩ := lane_bounds lo hi
  let l := i - offset cap i
  obtain ⟨fit, inv⟩ := shuffle l (by omega)
  let u := 2*(l%4)+l/4
  have eq : packed cap i = base i + u := by unfold packed; simp only [Nat.add_assoc]; rfl
  have b : base (packed cap i) = base i := by rw [eq]; unfold base; omega
  have u8 : packed cap i % 8 = u := by rw [eq]; unfold base; omega
  have u2 : packed cap i % 2 = u % 2 := by rw [eq]; unfold base; omega
  constructor
  · rw [source, offset, b, u8, u2, Nat.add_assoc, inv]
    exact Nat.add_sub_of_le le
  · omega

theorem packed_injective (lo : 8 ≤ cap) (hi : i < cap) (hj : j < cap)
    (eq : packed cap i = packed cap j) : i = j := by
  rw [← (packed_lane lo hi).1, eq, (packed_lane lo hj).1]

theorem packed_fits (lo : 8 ≤ cap) (hi : i < cap) (bound : cap < 64) : packed cap i < 64 := by
  have lt := (packed_lane lo hi).2
  unfold base at lt
  omega

def avx2 (cap q : Nat) (xs : List Nat) (stale : Nat → Nat) :=
  let live := (List.range xs.length).map (packed cap)
  (live.filter (fun b => decide (biased (read xs stale (source cap b)) < biased q))).length

theorem live_unique (lo : 8 ≤ cap) (fit : xs.length ≤ cap) :
    ((List.range xs.length).map (packed cap)).Nodup := by
  apply List.pairwise_map.mpr
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  simp only [List.length_range] at hi hj
  simp only [List.getElem_range]
  exact fun eq => (Nat.ne_of_lt lt) (packed_injective lo (by omega) (by omega) eq)

theorem avx2_rank (lo : 8 ≤ cap) (fit : xs.length ≤ cap) (keys : ∀ x ∈ xs, x < 2^64)
    (query : q < 2^64) (stale : Nat → Nat) : avx2 cap q xs stale = rank q xs := by
  simp only [avx2, List.filter_map, List.length_map]
  apply count_live
  intro i hi
  simp only [Function.comp_apply, (packed_lane lo (Nat.lt_of_lt_of_le hi fit)).1,
    read_live stale hi, sign_flip (keys _ (List.getElem_mem ..)) query, less]

end Mazesoba.Storage.Node
