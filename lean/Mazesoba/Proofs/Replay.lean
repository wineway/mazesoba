import Mazesoba.Replay
import Mazesoba.Proofs.Snapshot
import Mazesoba.Proofs.Step

namespace Mazesoba

/-- A legal history threads the book through the command relation. Each
observation includes the trades followed by exactly one result. -/
def History (cfg : Config) (s : Book) : List Command → Execution → Prop
  | [], obs => obs = (s, [])
  | c :: cs, obs =>
    ∃ out tail, Legal cfg s c out ∧ History cfg out.book cs tail ∧
      obs = (tail.1, out.events ++ tail.2)

variable {cfg : Config} {s : Book} {xs : List Command}

theorem run_append (cfg : Config) (s : Book) (xs ys : List Command) :
    run cfg s (xs ++ ys) =
      let p := run cfg s xs
      let q := run cfg p.1 ys
      (q.1, p.2 ++ q.2) := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons c cs ih => simp [run, ih, List.append_assoc]

theorem log_correct (h : WF cfg s) (fits : ∀ c ∈ xs, Fits cfg c) :
    WF cfg (run cfg s xs).1 ∧
    ∀ obs, History cfg s xs obs ↔ run cfg s xs = obs := by
  induction xs generalizing s with
  | nil => exact ⟨h, fun _ => eq_comm⟩
  | cons c cs ih =>
    have next := step_wf h (fits c (by simp))
    obtain ⟨valid, unique⟩ := ih next (fun x hx => fits x (by simp [hx]))
    refine ⟨valid, fun obs => ⟨?_, ?_⟩⟩
    · rintro ⟨out, tail, legal, history, rfl⟩
      obtain rfl := (step_iff_legal h c out).mpr legal
      obtain rfl := (unique tail).mp history
      rfl
    · rintro rfl
      exact ⟨_, _, (step_iff_legal h c _).mp rfl, (unique _).mpr rfl, rfl⟩

theorem every_prefix (h : WF cfg s) (fits : ∀ c ∈ xs, Fits cfg c)
    {pre : List Command} (starts : pre.IsPrefix xs) :
    WF cfg (run cfg s pre).1 ∧ ∀ obs, History cfg s pre obs ↔ run cfg s pre = obs :=
  log_correct h (fun c hc => fits c (starts.subset hc))

/-- Both the state and the exact event suffix agree after any restart.
Taking zs to be any prefix of the remaining log gives prefix equality. -/
theorem restart_prefix (h : WF cfg s) (fits : ∀ c ∈ xs, Fits cfg c) (zs : List Command) :
    let p := run cfg s xs
    let restored := restore cfg empty (capture cfg p.1)
    let suffix := run cfg restored.2 zs
    restored = (.none, p.1) ∧ run cfg s (xs ++ zs) = (suffix.1, p.2 ++ suffix.2) := by
  simp only [restore_capture (log_correct h fits).1, run_append, and_self]

theorem ready_partition (cfg : Config) (s : Book) (blocks : List (List Command)) :
    runReady cfg s blocks = run cfg s blocks.flatten := by
  induction blocks generalizing s with
  | nil => rfl
  | cons block rest ih => simp [runReady, run_append, ih]

theorem prefetch_inert (cfg : Config) (s : Book) (actions : List Action) :
    runHints cfg s actions = run cfg s (withoutHints actions) := by
  induction actions generalizing s with
  | nil => rfl
  | cons a rest ih =>
    cases a <;> simp [runHints, run, ih, withoutHints]

def resultCount (events : List Event) : Nat :=
  events.countP fun e => match e with
    | .result _ => true
    | .trade _ => false

private theorem event_count (ts : List Trade) (r : Result) (events : List Event) :
    resultCount (ts.map Event.trade ++ [.result r] ++ events) = resultCount events + 1 := by
  induction ts <;> simp_all [resultCount, List.countP_append]

theorem exactly_one_result (cfg : Config) (s : Book) (cs : List Command) :
    resultCount (run cfg s cs).2 = cs.length := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    rw [run]
    simp only [Outcome.events, event_count, ih, List.length_cons]

end Mazesoba
