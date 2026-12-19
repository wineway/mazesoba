import Mazesoba.Rules
import Mazesoba.Proofs.Queue

namespace Mazesoba

variable {cfg : Config} {d : Side} {t : Order} {r : Nat} {xs : List Order}

private theorem allocation_zero (d : Side) (t : Order) (prior : Nat)
    (h : t.qty.val ≤ prior) (xs : List Order) :
    allocation d t prior xs = ⟨xs, 0, []⟩ := by
  induction xs generalizing prior with
  | nil => simp [allocation, Nat.sub_eq_zero_of_le h]
  | cons m ms ih =>
    have tail := ih (prior + m.qty.val) (by omega)
    simp [allocation, Nat.sub_eq_zero_of_le h, tail]

private theorem allocation_sweep (d : Side) (t : Order) (prior : Nat) (xs : List Order)
    (pos : ∀ m ∈ xs, 0 < m.qty.val) :
    sweep d t (t.qty.val - prior) xs = allocation d t prior xs := by
  induction xs generalizing prior with
  | nil => rfl
  | cons m ms ih =>
    have hp := pos m (by simp)
    by_cases h : t.qty.val ≤ prior
    · rw [allocation_zero _ _ _ h]
      simp [sweep, Nat.sub_eq_zero_of_le h]
    have hq : t.qty.val - prior ≠ 0 := by omega
    cases he : before d t.price m.price with
    | false => simp [sweep, allocation, he]
    | true =>
      by_cases hm : m.qty.val ≤ t.qty.val - prior
      · have rec := ih (prior + m.qty.val) (fun y hy => pos y (by simp [hy]))
        rw [sweep, allocation, ← rec, ← Nat.sub_sub]
        simp [he, hq, hm, Nat.min_eq_left hm, Nat.ne_of_gt hp, fill]
      · have tail := allocation_zero d t (prior + m.qty.val) (by omega) ms
        have hlt : t.qty.val - prior < m.qty.val := by omega
        rw [sweep, allocation, tail]
        simp [he, hq, hm, Nat.min_eq_right (Nat.le_of_lt hlt), Nat.ne_of_lt hlt, fill]

/-- Equality includes the complete maker list and all ordered trade fields. -/
theorem sweep_prefix (d : Side) (t : Order) (xs : List Order)
    (pos : ∀ m ∈ xs, 0 < m.qty.val) :
    sweep d t t.qty.val xs = allocation d t 0 xs := by
  simpa using allocation_sweep d t 0 xs pos

@[simp] theorem filled_nil : filled [] = 0 := rfl
@[simp] theorem filled_cons (x : Trade) (xs : List Trade) :
    filled (x :: xs) = x.amount.val + filled xs := by simp [filled]

/-- The arithmetic facts do not require sortedness or any bound on quantities. -/
structure Balance (r : Nat) (xs : List Order) (w : Sweep) : Prop where
  taker : r = w.remaining + filled w.trades
  makers : volume xs = volume w.makers + filled w.trades
  length : w.makers.length ≤ xs.length
  count : w.trades.length ≤ xs.length
  freed : 0 < w.remaining → w.trades ≠ [] → w.makers.length < xs.length

theorem sweep_balance (d : Side) (t : Order) (r : Nat) (xs : List Order) :
    Balance r xs (sweep d t r xs) := by
  induction xs generalizing r with
  | nil => constructor <;> simp [sweep]
  | cons m ms ih =>
    rw [sweep]
    split
    · constructor <;> simp
    · split
      · have ⟨a, b, c, e, _⟩ := ih (r - m.qty.val)
        constructor <;> simp [fill] <;> omega
      · constructor <;> simp [fill] <;> omega

/-- A sweep removes a prefix and may reduce exactly the next head. -/
inductive Remainder : List Order → List Order → Prop where
  | same (xs) : Remainder xs xs
  | reduce (m : Order) (ms : List Order) (q : Nat) (pos : 0 < q) (lt : q < m.qty.val) :
      Remainder (m :: ms) ({ m with qty := ⟨q⟩ } :: ms)
  | drop (m : Order) {xs ys} : Remainder xs ys → Remainder (m :: xs) ys

theorem sweep_remainder (d : Side) (t : Order) (r : Nat) (xs : List Order) :
    Remainder xs (sweep d t r xs).makers := by
  induction xs generalizing r with
  | nil => exact .same []
  | cons m ms ih =>
    rw [sweep]
    split
    · exact .same _
    next h =>
      split
      · exact .drop m (ih _)
      · exact .reduce m ms (m.qty.val - r) (by omega) (by omega)

theorem Remainder.ids {ys : List Order} (h : Remainder xs ys) :
    (ys.map Order.id).Sublist (xs.map Order.id) := by
  induction h with
  | same | reduce => exact List.Sublist.refl _
  | drop m _ ih => exact .cons m.id ih

theorem Remainder.prices {ys : List Order} (h : Remainder xs ys) :
    (ys.map Order.price).Sublist (xs.map Order.price) := by
  induction h with
  | same | reduce => exact List.Sublist.refl _
  | drop m _ ih => exact .cons m.price ih

theorem Remainder.valid {ys : List Order} (h : Remainder xs ys)
    (v : ∀ o ∈ xs, o.Valid cfg) : ∀ o ∈ ys, o.Valid cfg := by
  induction h with
  | same => exact v
  | drop m _ ih => exact ih (fun o ho => v o (by simp [ho]))
  | reduce m ms q pos lt =>
    intro o ho
    rcases List.mem_cons.mp ho with rfl | tail
    · have ⟨⟨hi, hp, hq⟩, pp, _⟩ := v m (by simp)
      exact ⟨⟨hi, hp, Nat.lt_trans lt hq⟩, pp, pos⟩
    · exact v o (by simp [tail])

theorem Good.remainder {own ys : List Order} (h : Good cfg d own xs) (sub : Remainder xs ys) :
    Good cfg d own ys := by
  refine ⟨h.ownValid, sub.valid h.oppValid, h.ownSorted, ?_, ?_, ?_, ?_⟩
  · have hp : (xs.map Order.price).Pairwise (fun a b => before d.flip a b = true) :=
      List.pairwise_map.mpr h.oppSorted
    exact List.pairwise_map.mp (hp.sublist sub.prices)
  · simp only [List.map_append]
    exact (sub.ids.append_left _).nodup (by simpa only [List.map_append] using h.unique)
  · have len := sub.prices.length_le
    simp only [List.length_map] at len
    exact Nat.le_trans (Nat.add_le_add_left len _) h.capacity
  · intro x hx y hy
    have mem := sub.prices.subset (List.mem_map_of_mem hy)
    obtain ⟨z, hz, eq⟩ := List.mem_map.mp mem
    rw [← eq]
    exact h.spread _ hx _ hz

/-- If unfilled quantity remains, even the best surviving maker cannot cross. -/
theorem sweep_maximal (d : Side) (t : Order) (r : Nat) (xs : List Order)
    (ord : Sorted d.flip xs) :
    0 < (sweep d t r xs).remaining →
    ∀ y ∈ (sweep d t r xs).makers, before d t.price y.price = false := by
  induction xs generalizing r with
  | nil => simp [sweep]
  | cons m ms ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp ord
    rw [sweep]
    split
    next stop =>
      intro hr y hy
      have miss := stop.resolve_left (Nat.ne_of_gt hr)
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact miss
      · have priority := first _ hmem
        rw [before_flip] at priority
        apply Bool.eq_false_iff.mpr
        intro cross
        exact (Bool.eq_false_iff.mp miss) (before_trans cross priority)
    · split
      · exact ih _ tail
      · simp

end Mazesoba
