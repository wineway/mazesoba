import Mazesoba.Storage.X86

namespace Mazesoba.Storage.Node

abbrev Word := BitVec 64
abbrev Counters := Word × Word × Word × Word

def bump (acc : Word) (q x : Nat) :=
  acc - if x < q then BitVec.allOnes 64 else 0

def horizontal (v : Counters) :=
  (v.1 + v.2.2.1) + (v.2.1 + v.2.2.2)

def neonLoop (q : Nat) (v : Counters) : List Nat → Word
  | a :: b :: c :: d :: xs =>
    neonLoop q (bump v.1 q a, bump v.2.1 q b, bump v.2.2.1 q c, bump v.2.2.2 q d) xs
  | tail => horizontal v + BitVec.ofNat 64 (rank q tail)

def neon (q : Nat) (xs : List Nat) := (neonLoop q (0,0,0,0) xs).toNat

private theorem bump_eq (v : Word) (q x : Nat) :
    bump v q x = v + BitVec.ofNat 64 (if x < q then 1 else 0) := by
  unfold bump
  split
  · rw [← BitVec.negOne_eq_allOnes, BitVec.sub_neg]
  · simp

private theorem add_left (x y z : Word) : x + (y + z) = y + (x + z) := by
  rw [← BitVec.add_assoc, BitVec.add_comm x y, BitVec.add_assoc]

theorem neon_accumulates (q : Nat) (v : Counters) (xs : List Nat) :
    neonLoop q v xs = horizontal v + BitVec.ofNat 64 (rank q xs) := by
  match xs with
  | [] | [_] | [_,_] | [_,_,_] => rfl
  | a :: b :: c :: d :: tail =>
    rw [neonLoop, neon_accumulates]
    simp only [horizontal, bump_eq, rank_cons, BitVec.ofNat_add, BitVec.add_assoc, add_left,
      BitVec.add_comm]

theorem neon_rank (q : Nat) {xs : List Nat} (hi : xs.length < 64) : neon q xs = rank q xs := by
  have small := rank_le q xs
  rw [neon, neon_accumulates]
  simp [horizontal, Nat.mod_eq_of_lt (show rank q xs < 2^64 by omega)]

def lower64 (t : Target) (cap q : Nat) (xs : List Nat) (stale : Nat → Nat) :=
  if xs.length < 8 ∨ 64 ≤ cap then scalar q xs else
    match t with
    | .scalar => scalar q xs
    | .avx512 => avx512 cap q xs stale
    | .avx2 => avx2 cap q xs stale
    | .neon => neon q xs

theorem lower64_rank {cap q : Nat} {xs : List Nat} (fit : xs.length ≤ cap)
    (sorted : Sorted xs) (keys : ∀ x ∈ xs, x < 2^64) (query : q < 2^64)
    (t : Target) (stale : Nat → Nat) : lower64 t cap q xs stale = rank q xs := by
  unfold lower64
  split
  · exact scalar_rank q xs sorted
  cases t with
  | scalar => exact scalar_rank q xs sorted
  | avx512 => exact avx512_rank fit (by omega) sorted q stale
  | avx2 => exact avx2_rank (by omega) fit keys query stale
  | neon => exact neon_rank q (by omega)

def high (x : Nat) := x / 2^64
def low (x : Nat) := x % 2^64

theorem join_price (x : Nat) : high x * 2^64 + low x = x := by unfold high low; omega

theorem lex_price (x q : Nat) :
    x < q ↔ high x < high q ∨ high x = high q ∧ low x < low q := by
  unfold high low
  omega

theorem high_mono {x y : Nat} (le : x ≤ y) : high x ≤ high y := by unfold high; omega

theorem sorted_high {xs : List Nat} (h : Sorted xs) : Sorted (xs.map high) :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun le => high_mono le) h)

theorem uniform {xs : List Nat} {a b : Nat} (h : Sorted xs) (first : xs.head? = some a)
    (last : xs.getLast? = some b) (same : high a = high b) :
    ∀ x ∈ xs, high x = high a := by
  intro x hx
  have lo : a ≤ x := by
    obtain ⟨ys, rfl⟩ := List.head?_eq_some_iff.mp first
    rcases List.mem_cons.mp hx with rfl | tail
    · exact Nat.le_refl _
    exact (List.pairwise_cons.mp h).1 x tail
  have hi : x ≤ b := by
    obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp last
    rcases List.mem_append.mp hx with rest | end'
    · exact (List.pairwise_append.mp h).2.2 x rest b (by simp)
    · simp [List.mem_singleton.mp end']
  unfold high at *
  omega

theorem sorted_low {xs : List Nat} {a : Nat} (h : Sorted xs)
    (same : ∀ x ∈ xs, high x = a) : Sorted (xs.map low) := by
  apply List.pairwise_map.mpr
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  have le := List.pairwise_iff_getElem.mp h i j hi hj lt
  have eq := (same _ (List.getElem_mem hi)).trans (same _ (List.getElem_mem hj)).symm
  unfold high at eq
  unfold low
  omega

def more (q x : Nat) := high x == high q && decide (low x < low q)

private theorem finish_low {xs : List Nat} (h : Sorted xs) (q : Nat) :
    let i := rank (high q) (xs.map high)
    i + ((xs.drop i).takeWhile (more q)).length = rank q xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp h
    by_cases lt : high a < high q
    · have aq := (lex_price a q).mpr (.inl lt)
      simp only [List.map_cons, rank_cons, if_pos lt, if_pos aq, Nat.add_comm 1,
        List.drop_succ_cons]
      have step := ih tail
      dsimp only at step
      omega
    · have no : rank (high q) ((a :: xs).map high) = 0 := by
        apply rank_zero
        intro b hb
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
        rcases List.mem_cons.mp hx with rfl | mem
        · omega
        exact Nat.le_trans (Nat.le_of_not_gt lt) (high_mono (first x mem))
      have same : ∀ x ∈ a :: xs, more q x = less q x := by
        intro x hx
        have ge : high q ≤ high x := by
          rcases List.mem_cons.mp hx with rfl | mem
          · omega
          exact Nat.le_trans (Nat.le_of_not_gt lt) (high_mono (first x mem))
        apply Bool.eq_iff_iff.mpr
        simp only [more, less, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, lex_price x q]
        omega
      have eq : ∀ ys : List Nat, (∀ x ∈ ys, more q x = less q x) →
          ys.takeWhile (more q) = ys.takeWhile (less q) := by
        intro ys hy
        induction ys with
        | nil => rfl
        | cons y ys rec =>
          simp only [List.takeWhile_cons, hy y (by simp), rec (fun x hx => hy x (by simp [hx]))]
      simp only [no, List.drop_zero, Nat.zero_add, eq _ same, rank_scan h]

def splitLower (t : Target) (cap q : Nat) (xs : List Nat) (stale : Nat → Nat) :=
  match xs.head?, xs.getLast? with
  | some a, some b =>
    if high a = high b then
      if high q = high a then lower64 t cap (low q) (xs.map low) stale
      else if high q < high a then 0 else xs.length
    else
      let pos := lower64 t cap (high q) (xs.map high) stale
      pos + ((xs.drop pos).takeWhile (more q)).length
  | _, _ => 0

theorem split_rank {xs : List Nat} {cap q : Nat} (fit : xs.length ≤ cap) (h : Sorted xs)
    (keys : ∀ x ∈ xs, x < 2^128) (query : q < 2^128) (t : Target) (stale : Nat → Nat) :
    splitLower t cap q xs stale = rank q xs := by
  unfold splitLower
  cases first : xs.head? with
  | none => simp [List.head?_eq_none_iff.mp first]
  | some a =>
    cases last : xs.getLast? with
    | none => simp [List.getLast?_eq_none_iff.mp last]
    | some b =>
      dsimp only
      split
      next uniform' =>
        have all := uniform h first last uniform'
        split
        next same =>
          rw [lower64_rank (q := low q) (cap := cap) (by simpa) (sorted_low h all) (by
            intro k hk
            obtain ⟨x, _, rfl⟩ := List.mem_map.mp hk
            exact Nat.mod_lt _ (by decide : 0 < 2^64)) (Nat.mod_lt _ (by decide : 0 < 2^64))]
          unfold rank
          rw [List.filter_map, List.length_map]
          congr 1
          apply List.filter_congr
          intro x hx
          have eq := (all x hx).trans same.symm
          apply Bool.eq_iff_iff.mpr
          simp [Function.comp, less, lex_price x q, eq]
        next diff =>
          split
          next smaller =>
            symm
            apply rank_zero
            intro x hx
            have he := all x hx
            unfold high at *
            omega
          next larger =>
            symm
            apply rank_all
            intro x hx
            have he := all x hx
            unfold high at *
            omega
      next =>
        have highKeys : ∀ x ∈ xs.map high, x < 2^64 := by
          intro y hy
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          have := keys x hx
          unfold high
          omega
        rw [lower64_rank (by simpa) (sorted_high h) highKeys (by unfold high; omega)]
        exact finish_low h q

def lower (p : Policy) (w : Width) (cap q : Nat) (xs : List Nat) (stale : Nat → Nat) :=
  match w with
  | .w64 => lower64 p.search cap q xs stale
  | .w128 =>
    if p.split then splitLower p.search cap q xs stale else (xs.takeWhile (less q)).length

theorem lower_rank {xs : List Nat} {cap q : Nat} {w : Width} (fit : xs.length ≤ cap)
    (sorted : Sorted xs) (keys : ∀ x ∈ xs, x < 2^w.bits) (query : q < 2^w.bits)
    (p : Policy) (stale : Nat → Nat) : lower p w cap q xs stale = rank q xs := by
  cases w with
  | w64 => exact lower64_rank fit sorted keys query _ _
  | w128 =>
    rw [lower]
    split
    · exact split_rank fit sorted keys query _ _
    · exact rank_scan sorted q

end Mazesoba.Storage.Node
