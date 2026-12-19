import Mazesoba.Bounded
import Mazesoba.Proofs.Sweep

namespace Mazesoba.Words

variable {cfg : Config}

private theorem zero_iff {w : Nat} (x : BitVec w) : x = 0 ↔ x.toNat = 0 := by
  rw [BitVec.toNat_eq]
  simp

private theorem decode_before (d : Side) (x y : P cfg) :
    wBefore d x y = before d ⟨x.toNat⟩ ⟨y.toNat⟩ := by
  cases d <;> simp [wBefore, before, BitVec.le_def]

private theorem decode_enqueue (d : Side) (o : WOrder cfg) (xs : List (WOrder cfg)) :
    (wEnqueue d o xs).map WOrder.decode =
      enqueue d o.decode (xs.map WOrder.decode) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [wEnqueue, List.map_cons, enqueue, decode_before]
    unfold WOrder.decode at *
    split <;> simp_all

/-- Align each fill with the next maker, checking each amount against both
operands before subtraction and every intermediate remainder against Q. -/
def SafeFills (q : Q cfg) : Q cfg → List (WOrder cfg) → List (WTrade cfg) → Prop
  | r, _, [] => r ≤ q
  | _, [], _ :: _ => False
  | r, m :: ms, f :: fs =>
    r ≤ q ∧ f.amount ≤ m.qty ∧ f.amount ≤ r ∧ SafeFills q (r - f.amount) ms fs

theorem sweep_safe (d : Side) (t : WOrder cfg) (r : Q cfg) (xs : List (WOrder cfg))
    (bound : r ≤ t.qty) : SafeFills t.qty r xs (wSweep d t r xs).trades := by
  induction xs generalizing r with
  | nil => exact bound
  | cons m ms ih =>
    rw [wSweep]
    split
    · exact bound
    · split
      next le =>
        have lower : r - m.qty ≤ r := BitVec.le_def.mpr (by
          rw [BitVec.toNat_sub_of_le le]
          exact Nat.sub_le ..)
        exact ⟨bound, BitVec.le_refl _, le, ih _ (BitVec.le_trans lower bound)⟩
      next gt =>
        have le : r ≤ m.qty := BitVec.le_def.mpr (by
          have := mt BitVec.le_def.mpr gt
          omega)
        refine ⟨bound, le, BitVec.le_refl _, ?_⟩
        simp [SafeFills, BitVec.le_def]

/-- The two subtraction branches use opposite inequalities. This proof
works for all word inputs, including zero and maximum representable values. -/
theorem decode_sweep (d : Side) (t : WOrder cfg) (r : Q cfg) (xs : List (WOrder cfg)) :
    (wSweep d t r xs).decode = sweep d t.decode r.toNat (xs.map WOrder.decode) := by
  induction xs generalizing r with
  | nil => rfl
  | cons m ms ih =>
    rw [wSweep, List.map_cons, sweep, decode_before]
    simp only [zero_iff]
    have b : before d ⟨t.price.toNat⟩ ⟨m.price.toNat⟩ =
        before d t.decode.price m.decode.price := rfl
    rw [b]
    split
    · rfl
    · by_cases le : m.qty ≤ r
      · have next := ih (r - m.qty)
        rw [BitVec.toNat_sub_of_le le] at next
        have hn : m.decode.qty.val ≤ r.toNat := BitVec.le_def.mp le
        rw [if_pos le, if_pos hn]
        change _ = sweep d t.decode (r.toNat - m.decode.qty.val) _ at next
        rw [← next]
        rfl
      · have hn : ¬ m.decode.qty.val ≤ r.toNat := fun h => le (BitVec.le_def.mpr h)
        have gt : r ≤ m.qty := BitVec.le_def.mpr (by
          have : ¬ m.qty.toNat ≤ r.toNat := hn
          omega)
        rw [if_neg le, if_neg hn]
        simp [WSweep.decode, WTrade.decode, WOrder.decode, fill, BitVec.toNat_sub_of_le gt]

/-- The final reported subtraction also stays within the word. -/
theorem remaining_le (d : Side) (t : WOrder cfg) (r : Q cfg) (xs : List (WOrder cfg)) :
    (wSweep d t r xs).remaining ≤ r := by
  have balance := (sweep_balance d t.decode r.toNat (xs.map WOrder.decode)).taker
  rw [← decode_sweep] at balance
  exact BitVec.le_def.mpr (Nat.le.intro balance.symm)

private theorem decode_proposal (d : Side) (t : WOrder cfg) (xs : List (WOrder cfg))
    (w : WSweep cfg) :
    (wProposal d t xs w).decode = proposal d t.decode (xs.map WOrder.decode) w.decode := by
  cases d <;> simp only [wProposal, WBook.decode, proposal, orient, WSweep.decode, zero_iff]
  all_goals split
  all_goals first | rfl | rw [decode_enqueue]; rfl

private theorem decode_side (s : WBook cfg) (d : Side) :
    s.decode.side d = (s.side d).map WOrder.decode := by cases d <;> rfl

private theorem decode_size (s : WBook cfg) :
    s.decode.size = s.bids.length + s.asks.length := by simp [Book.size, WBook.decode]

private theorem decode_execute (s : WBook cfg) (d : Side) (t : WOrder cfg) :
    (wExecute s d t).decode = execute cfg s.decode d t.decode := by
  have sub := BitVec.toNat_sub_of_le (remaining_le d t t.qty (s.side d.flip))
  have eq : t.decode.qty.val = t.qty.toNat := rfl
  simp only [execute, wExecute, eq, decode_side, ← decode_sweep, ← decode_proposal, decode_size]
  split
  · rfl
  · simp only [WOutcome.decode, sub]
    rfl

private theorem id_mem (s : WBook cfg) (id : ID) :
    id.toNat ∈ s.decode.ids ↔ id ∈ s.ids := by
  simp [Book.ids, Book.orders, WBook.decode, WOrder.decode, WBook.ids,
    Function.comp_def, ← BitVec.toNat_eq]

private theorem erase_decode (id : ID) (xs : List (WOrder cfg)) :
    (xs.filter (fun x => x.id != id)).map WOrder.decode =
      eraseId id.toNat (xs.map WOrder.decode) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold eraseId at *
    by_cases eq : x.id = id
    · simp [WOrder.decode, eq, ih]
    · have ne : x.id.toNat ≠ id.toNat := fun he => eq (BitVec.eq_of_toNat_eq he)
      simp [WOrder.decode, eq, ne, ih]

/-- No assumption of well-formedness is needed for this local simulation.
All fields here are already words of the selected width. -/
theorem decode_step (s : WBook cfg) (c : WCommand cfg) :
    (wStep s c).decode = step cfg s.decode c.decode := by
  cases c with
  | cancel id =>
    simp only [wStep, WCommand.decode, step, cancel, id_mem]
    split
    · simp only [wSilent, WOutcome.decode, WBook.decode, erase_decode]
      rfl
    · rfl
  | limit b t =>
    have priceEq : t.decode.price.val = t.price.toNat := rfl
    have qtyEq : t.decode.qty.val = t.qty.toNat := rfl
    have idEq : t.decode.id = t.id.toNat := rfl
    simp only [wStep, WCommand.decode, step, zero_iff, priceEq, qtyEq, idEq, id_mem]
    cases direction b
    · rfl
    · simp only
      split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · exact decode_execute ..

theorem decode_run (s : WBook cfg) (cs : List (WCommand cfg)) :
    wRun s cs = run cfg s.decode (cs.map WCommand.decode) := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    rw [wRun, List.map_cons, run, ← decode_step, ih]
    rfl

end Mazesoba.Words
