import Mazesoba.Proofs.Capacity

namespace Mazesoba

variable {cfg : Config} {s : Book} {c : Command} {t : Order}

private theorem execute_legal (h : WF cfg s) (d : Side) (positive : 0 < t.qty.val) :
    execute cfg s d t =
      if atCapacity cfg s d t then silent s .capacity_exceeded else acceptedOutput s d t := by
  have agree := sweep_prefix d t (s.side d.flip)
    (fun x hx => ((h.sides d).oppValid x hx).2.2)
  have bal := (sweep_balance d t t.qty.val (s.side d.flip)).taker
  have eq : t.qty.val - (sweep d t t.qty.val (s.side d.flip)).remaining =
      filled (sweep d t t.qty.val (s.side d.flip)).trades := by omega
  simp only [execute, ← proposal_overflow h d positive, acceptedOutput, ← agree, eq]
  rw [proposal, enqueue_fifo]

theorem step_iff_legal (h : WF cfg s) (c : Command) (out : Outcome) :
    step cfg s c = out ↔ Legal cfg s c out := by
  cases c with
  | cancel id =>
    simp only [Legal, step, cancel]
    split <;> exact eq_comm
  | limit e =>
    simp only [Legal, step]
    cases direction e.side with
    | none => exact eq_comm
    | some d =>
      by_cases p : e.order.price.val = 0
      · simp only [p, if_true]; exact eq_comm
      by_cases q : e.order.qty.val = 0
      · simp only [p, q, if_false, if_true]; exact eq_comm
      simp only [p, q, if_false, execute_legal h d (Nat.pos_of_ne_zero q)]
      split
      · exact eq_comm
      · split <;> exact eq_comm

theorem unique_step (h : WF cfg s) (c : Command) :
    ∃ out, Legal cfg s c out ∧ ∀ other, Legal cfg s c other → out = other := by
  refine ⟨step cfg s c, (step_iff_legal h c _).mp rfl, ?_⟩
  exact fun other => (step_iff_legal h c other).mpr

theorem step_wf (h : WF cfg s) (fits : Fits cfg c) : WF cfg (step cfg s c).book := by
  cases c with
  | cancel id =>
    simp only [step, cancel]
    split
    · exact erase_wf h id
    · exact h
  | limit e =>
    rw [step]
    split
    · exact h
    next d _ =>
      split
      · exact h
      next p =>
        split
        · exact h
        next q =>
          split
          · exact h
          next fresh =>
            exact execute_wf h d ⟨fits, Nat.pos_of_ne_zero p, Nat.pos_of_ne_zero q⟩ fresh

def Rejected (code : Status) : Prop := code ≠ .accepted ∧ code ≠ .cancelled

theorem reject_atomic (cfg : Config) (s : Book) (c : Command)
    (rejected : Rejected (step cfg s c).result.code) :
    step cfg s c = silent s (step cfg s c).result.code := by
  cases c with
  | cancel id =>
    simp only [step, cancel] at rejected ⊢
    split
    · simp_all [Rejected, silent]
    · rfl
  | limit e =>
    simp only [step, execute] at rejected ⊢
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · simp_all [Rejected]

end Mazesoba
