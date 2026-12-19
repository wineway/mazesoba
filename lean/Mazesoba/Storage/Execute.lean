import Mazesoba.Storage.Finish

/-! Checked single-command execution. Missing resources and invalid
accesses produce a fault with the emitted prefix, never a rejection. -/

namespace Mazesoba.Storage

variable {p : Policy} {cfg : Config} {s : Book} {b : Impl p cfg.priceWidth}
  {t : Order} {saved : Id.Addr} {c : Command}

abbrev Reply (p : Policy) (w : Width) := Stream (Impl p w × Result)

def execute (cfg : Config) (b : Impl p cfg.priceWidth) (d : Side) (t : Order) (saved : Id.Addr) :
    Reply p cfg.priceWidth :=
  let run := loop (concrete cfg p) d t b t.qty.val b.orders.size
  ⟨run.trades, run.answer.bind fun (mid, rem) => finish cfg mid d t rem saved⟩

theorem execute_ok (r : Rep cfg b s) (d : Side) (valid : t.Valid cfg) (fresh : t.id ∉ s.ids)
    (v : Id.Vacancy p.ids cfg.capacity b.ids t.id saved) :
    let expected := Mazesoba.execute cfg s d t
    ∃ out, execute cfg b d t saved = ⟨expected.trades, some (out, expected.result)⟩ ∧
      Rep cfg out expected.book := by
  have enough : (s.side d.flip).length ≤ b.orders.size := by
    rw [r.size, ← size_sides s d]; omega
  obtain ⟨mid, run, post, stable, same⟩ :=
    loop_ok (concrete_ok cfg p) d t r t.qty.val b.orders.size _ rfl enough
  obtain ⟨out, result, events, valid⟩ := finish_ok r valid fresh v post stable same
  exact ⟨out, by simp [execute, run, result, events], valid⟩

def commandId : Command → Nat
  | .limit e => e.order.id
  | .cancel id => id

def execHash (cfg : Config) (b : Impl p cfg.priceWidth) (c : Command) (hash : Nat) :
    Reply p cfg.priceWidth :=
  match c with
  | .cancel id =>
    ⟨[], (applyCancel cfg b id hash).map fun (out, code) => (out, status code)⟩
  | .limit e =>
    match direction e.side with
    | none => done (b, status .invalid_side)
    | some d =>
      if e.order.price.val = 0 then done (b, status .invalid_price)
      else if e.order.qty.val = 0 then done (b, status .invalid_quantity)
      else
        match Id.lookupUsing b.fields.count p cfg.capacity b.ids e.order.id hash with
        | none => fault
        | some (.hit _) => done (b, status .duplicate_id)
        | some (.miss addr) => execute cfg b d e.order addr

def exec (cfg : Config) (b : Impl p cfg.priceWidth) (c : Command) :=
  execHash cfg b c (mixId (commandId c))

/-- No interface hypothesis remains. All policy switches share this
forward simulation, including the price and quantity width choices. -/
theorem exec_refines_step (r : Rep cfg b s) (fits : Fits cfg c) :
    ∃ out, exec cfg b c = ⟨(step cfg s c).trades, some (out, (step cfg s c).result)⟩ ∧
      Rep cfg out (step cfg s c).book := by
  cases c with
  | cancel id =>
    obtain ⟨out, applied, rep⟩ := apply_cancel r id
    refine ⟨out, ?_, rep⟩
    simp only [exec, execHash, commandId, applied, step, cancel]
    split <;> rfl
  | limit e =>
    simp only [exec, execHash, step, commandId, Id.Fields.lookup_ok r.fields r.ids]
    cases direction e.side with
    | none => exact ⟨b, rfl, r⟩
    | some d =>
      by_cases price : e.order.price.val = 0
      · exact ⟨b, by simp [price, done, status, silent], by simpa [price, silent] using r⟩
      by_cases qty : e.order.qty.val = 0
      · exact ⟨b, by simp [price, qty, done, status, silent], by simpa [price, qty, silent] using r⟩
      simp only [if_neg price, if_neg qty]
      by_cases duplicate : e.order.id ∈ s.ids
      · obtain ⟨cell, _, _, hit⟩ := r.hit duplicate
        unfold Id.lookup at hit
        rw [if_pos duplicate, hit]
        exact ⟨b, rfl, r⟩
      obtain ⟨addr, miss, vacant⟩ := r.fresh duplicate
      unfold Id.lookup at miss
      rw [if_neg duplicate, miss]
      exact execute_ok r d ⟨fits, Nat.pos_of_ne_zero price, Nat.pos_of_ne_zero qty⟩ duplicate vacant

theorem exec_legal (r : Rep cfg b s) (fits : Fits cfg c) (out : Outcome)
    (legal : Legal cfg s c out) :
    ∃ next, exec cfg b c = ⟨out.trades, some (next, out.result)⟩ ∧ Rep cfg next out.book := by
  rw [← (step_iff_legal r.wf c out).mpr legal]
  exact exec_refines_step r fits

theorem no_late_rejection (r : Rep cfg b s) (fits : Fits cfg c)
    (sent : (exec cfg b c).trades ≠ []) :
    ∃ out result, (exec cfg b c).answer = some (out, result) ∧ result.code = .accepted ∧
      Rep cfg out (step cfg s c).book := by
  obtain ⟨out, he, rep⟩ := exec_refines_step r fits
  rw [he] at sent ⊢
  refine ⟨out, (step cfg s c).result, rfl, ?_, rep⟩
  change (step cfg s c).trades ≠ [] at sent
  cases c with
  | cancel id => simp [step, cancel, silent] at sent; split at sent <;> contradiction
  | limit e =>
    simp only [step, Mazesoba.execute, silent] at sent ⊢
    split <;> repeat' split
    all_goals simp_all

end Mazesoba.Storage
