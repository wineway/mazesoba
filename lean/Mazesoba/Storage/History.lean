import Mazesoba.Storage.Ready
import Mazesoba.Storage.Placement

/-! Observational refinement for finite logs, including restarts across
different order pools, slot budgets, indexes, targets, schedules and windows. -/

namespace Mazesoba.Storage

open Words

variable {p q : Policy} {cfg : Config} {b : Impl p cfg.priceWidth} {s : Book}
  {xs pre : List Command}

theorem every_prefix (r : Rep cfg b s) (fits : ∀ c ∈ xs, Fits cfg c)
    (starts : pre.IsPrefix xs) (batch : Batch) :
    let expected := run cfg s pre
    ∃ out, applyReady cfg b batch pre = ⟨expected.2, some out⟩ ∧
      Rep cfg out expected.1 ∧ Observes cfg out expected.1 ∧
      resultCount expected.2 = pre.length ∧
      ∀ obs, History cfg s pre obs ↔ expected = obs := by
  obtain ⟨out, he, post⟩ := run_refines (xs := pre) r (fun c hc => fits c (starts.subset hc))
  rw [apply_ready]
  exact ⟨out, he, post, observe_rep post, exactly_one_result ..,
    (Mazesoba.every_prefix r.wf fits starts).2⟩

/-- Restart after any committed prefix. The source can also continue
without a restart. Both suffixes have identical events and observations,
and the joined trace is the unique legal history of the entire input. -/
theorem cross_policy_restart (r : Rep cfg b s) (valid : q.OK cfg) (a z : Batch)
    (pre : List Command) (spans : List (List Command))
    (fits : ∀ c ∈ pre ++ spans.flatten, Fits cfg c) :
    let first := run cfg s pre
    let last := run cfg first.1 spans.flatten
    let joined := (last.1, first.2 ++ last.2)
    ∃ src snap dst uninterrupted out,
      applyReady cfg b a pre = ⟨first.2, some src⟩ ∧
      Rep cfg src first.1 ∧ Impl.snapshot cfg src = some snap ∧
      restore cfg (.init q cfg) snap = some (.none, dst) ∧ Rep cfg dst first.1 ∧
      applyReady cfg src a spans.flatten = ⟨last.2, some uninterrupted⟩ ∧
      series cfg dst z spans = ⟨last.2, some out⟩ ∧
      Rep cfg uninterrupted last.1 ∧ Rep cfg out last.1 ∧
      Observes cfg uninterrupted last.1 ∧ Observes cfg out last.1 ∧
      resultCount joined.2 = (pre ++ spans.flatten).length ∧
      (∀ obs, History cfg s (pre ++ spans.flatten) obs ↔ joined = obs) ∧
      joined = wRun (encodeBook cfg s) ((pre ++ spans.flatten).map (encodeCommand cfg)) := by
  have left : ∀ c ∈ pre, Fits cfg c := fun c hc => fits c (List.mem_append_left _ hc)
  have right : ∀ c ∈ spans.flatten, Fits cfg c := fun c hc => fits c (List.mem_append_right _ hc)
  obtain ⟨src, start, post⟩ := run_refines r left
  obtain ⟨snap, dst, captured, loaded, back⟩ := migrate post valid
  obtain ⟨uninterrupted, continued, source⟩ := run_refines post right
  obtain ⟨out, resumed, target⟩ := run_refines back right
  have count := exactly_one_result cfg s (pre ++ spans.flatten)
  have history := (log_correct r.wf fits).2
  have words := encoded_run r.wf fits
  rw [run_append] at count history words
  simp only [apply_ready, ready_partition]
  exact ⟨src, snap, dst, uninterrupted, out, start, post, captured, loaded, back,
    continued, resumed, source, target, observe_rep source, observe_rep target,
    count, history, words.symm⟩

def defaultCfg (n : Nat) : Config := ⟨2, 3, .w64, .w64, n⟩

def defaultPolicy (start width : Nat) : Policy := { start, width }

/-- A concrete entry point with the default C++ template parameters. -/
theorem default_book {n start width : Nat} (pos : 0 < n) (small : n < 2^32)
    (price : start < 2^64) (size : width ≤ sentinel)
    (last : 0 < width → start + (width - 1) < 2^64)
    (cs : List Command) (fits : ∀ c ∈ cs, Fits (defaultCfg n) c) :
    let cfg := defaultCfg n
    let init := Impl.init (defaultPolicy start width) cfg
    let expected := run cfg empty cs
    ∃ out, applyReady cfg init {mode := .scalar} cs = ⟨expected.2, some out⟩ ∧
      Rep cfg out expected.1 ∧ Observes cfg out expected.1 ∧
      ∀ obs, History cfg empty cs obs ↔ expected = obs := by
  have valid : (defaultPolicy start width).OK (defaultCfg n) :=
    ⟨⟨by change 2 ≤ 19; decide, by change 3 ≤ 19; decide, pos, small⟩, price, size, last,
      by simp [defaultPolicy], Or.inl rfl⟩
  obtain ⟨out, he, rep⟩ := run_refines (init_rep valid) fits
  exact ⟨out, (apply_ready ..).trans he, rep, observe_rep rep,
    (log_correct (empty_wf _) fits).2⟩

end Mazesoba.Storage
