import Mazesoba.Storage.Prefetch
import Mazesoba.Storage.Restore

namespace Mazesoba.Storage

variable {p : Policy} {cfg : Config} {s : Book} {w : Width} {b : Impl p cfg.priceWidth}
  {xs : List Command} {tasks : List Work}

structure Report (σ : Type) where
  events : List Event
  answer : Option σ
  deriving Repr

def Report.follow {σ : Type} (x : Report σ) (f : σ → Report σ) : Report σ :=
  match x.answer with
  | none => x
  | some b =>
    let next := f b
    ⟨x.events ++ next.events, next.answer⟩

def publish (r : Reply p w) : Report (Impl p w) :=
  let trades := r.trades.map Event.trade
  match r.answer with
  | none => ⟨trades, none⟩
  | some (out, result) => ⟨trades ++ [.result result], some out⟩

/-- The trace is separate from the public report. An unsuccessful probe
still has a trace entry, with no target addresses. -/
inductive Access where
  | hint (op : Hint) (addresses : List Address)
  | apply (cmd : Command) (hash : Nat)
  deriving DecidableEq, Repr

def Access.work : Access → Work
  | .hint op _ => .hint op
  | .apply c h => .apply c h

structure Execution (σ : Type) where
  report : Report σ
  trace : List Access
  deriving Repr

namespace Execution

variable {σ : Type} (resolve : σ → Hint → List Address)
  (execute : σ → Command → Nat → Report σ)

/-- Fixed and tracked books share the same dispatcher. Only an apply can
change the state in which a subsequent probe resolves its addresses. -/
def dispatch (b : σ) : List Work → Execution σ
  | [] => ⟨⟨[], some b⟩, []⟩
  | .fault :: _ => ⟨⟨[], none⟩, []⟩
  | .hint op :: rest =>
    let targets := resolve b op
    let tail := dispatch b rest
    ⟨tail.report, .hint op targets :: tail.trace⟩
  | .apply c hash :: rest =>
    let first := execute b c hash
    match first.answer with
    | none => ⟨first, [.apply c hash]⟩
    | some next =>
      let tail := dispatch next rest
      ⟨⟨first.events ++ tail.report.events, tail.report.answer⟩, .apply c hash :: tail.trace⟩

theorem report_apply (b : σ) (c : Command) (h : Nat) (rest : List Work) :
    (dispatch resolve execute b (.apply c h :: rest)).report =
      (execute b c h).follow (fun next => (dispatch resolve execute next rest).report) := by
  cases e : (execute b c h).answer <;> simp [dispatch, Report.follow, e]

/-- Erasure preserves the entire report, even the prefix of a hypothetical fault. -/
theorem erase (b : σ) (well : Prepared tasks xs) :
    (dispatch resolve execute b tasks).report =
      (dispatch resolve execute b (direct xs)).report := by
  induction well generalizing b with
  | nil => rfl
  | hint _ _ ih => exact ih b
  | apply c _ ih =>
    rw [report_apply, direct, List.map_cons, report_apply]
    exact congrArg _ (funext ih)

/-- No successful execution can drop a hint, even one with zero targets.
The trace also retains every command boundary and its prepared hash. -/
theorem complete (b : σ) (tasks : List Work)
    (ok : (dispatch resolve execute b tasks).report.answer.isSome) :
    (dispatch resolve execute b tasks).trace.map Access.work = tasks := by
  induction tasks generalizing b with
  | nil => rfl
  | cons task rest ih =>
    cases task with
    | fault => contradiction
    | hint op =>
      simp only [dispatch, List.map_cons, Access.work]
      exact congrArg _ (ih b ok)
    | apply c h =>
      cases step : (execute b c h).answer with
      | none => simp [dispatch, step] at ok
      | some next =>
        simp only [dispatch, step, List.map_cons, Access.work] at ok ⊢
        exact congrArg _ (ih next ok)

variable (safe : σ → Address → Prop)

/-- Replay the recorded commands against the evolving state, checking
each address at issue time, before the next mutation can reuse it. -/
def Safe (b : σ) : List Access → Prop
  | [] => True
  | .hint op addresses :: rest =>
    addresses = resolve b op ∧ (∀ a ∈ addresses, safe b a) ∧ Safe b rest
  | .apply c h :: rest =>
    h = hashOf c ∧ match (execute b c h).answer with
      | none => False
      | some next => Safe next rest

theorem dispatch_safe {b : σ} (inv : σ → Prop) (valid : inv b)
    (hints : ∀ z, inv z → ∀ op a, a ∈ resolve z op → safe z a)
    (step : ∀ z, inv z → ∀ c, Fits cfg c →
      ∃ next, (execute z c (hashOf c)).answer = some next ∧ inv next)
    (well : Prepared tasks xs) (fits : ∀ c ∈ xs, Fits cfg c) :
    Safe resolve execute safe b (dispatch resolve execute b tasks).trace := by
  induction well generalizing b with
  | nil => trivial
  | hint op _ ih => exact ⟨rfl, hints b valid op, ih valid fits⟩
  | apply c _ ih =>
    obtain ⟨next, ok, post⟩ := step b valid c (fits c List.mem_cons_self)
    simp only [dispatch, ok, Safe, true_and]
    exact ih post (fun x hx => fits x (List.mem_cons_of_mem _ hx))

end Execution

def executeWork (cfg : Config) (b : Impl p cfg.priceWidth) (c : Command) (h : Nat) :=
  publish (execHash cfg b c h)

def dispatch (cfg : Config) (b : Impl p cfg.priceWidth) (tasks : List Work) :=
  (Execution.dispatch (resolveHint cfg) (executeWork cfg) b tasks).report

theorem dispatch_direct (cfg : Config) (b : Impl p cfg.priceWidth)
    (well : Prepared tasks xs) : dispatch cfg b tasks = dispatch cfg b (direct xs) :=
  Execution.erase _ _ b well

theorem prefetch_trace_safe (r : Rep cfg b s) (batch : Batch) (fits : ∀ c ∈ xs, Fits cfg c) :
    Execution.Safe (resolveHint cfg) (executeWork cfg) (Address.Safe cfg) b
      (Execution.dispatch (resolveHint cfg) (executeWork cfg) b (plan batch xs)).trace := by
  apply Execution.dispatch_safe _ _ _ (fun z => ∃ book, Rep cfg z book) ⟨s,r⟩ _ _ (plan_ok batch xs) fits
  · rintro z ⟨_, rep⟩ op
    exact resolveHint_safe rep op
  · rintro z ⟨_, rep⟩ c fit
    obtain ⟨next, result, post⟩ := exec_refines_step rep fit
    unfold exec at result
    exact ⟨next, by simp [executeWork, hashOf, result, publish], _, post⟩

def runExec (cfg : Config) (b : Impl p cfg.priceWidth) (xs : List Command) :=
  dispatch cfg b (direct xs)

def applyReady (cfg : Config) (b : Impl p cfg.priceWidth) (batch : Batch) (xs : List Command) :=
  dispatch cfg b (plan batch xs)

/-- The C++ entry point rejects a staged schedule on a linear table at
instantiation. The internal erasure theorem covers arbitrary work lists. -/
def readyTrace (cfg : Config) (b : Impl p cfg.priceWidth) (batch : Batch) (xs : List Command) :=
  if batch.allowed p.ids then
    some (Execution.dispatch (resolveHint cfg) (executeWork cfg) b (plan batch xs))
  else none

theorem readyTrace_report (cfg : Config) (b : Impl p cfg.priceWidth) (batch : Batch)
    (xs : List Command) (ok : batch.allowed p.ids) :
    (readyTrace cfg b batch xs).map Execution.report = some (runExec cfg b xs) := by
  rw [readyTrace, if_pos ok]
  exact congrArg some (dispatch_direct cfg b (plan_ok batch xs))

theorem readyTrace_allowed (cfg : Config) (b : Impl p cfg.priceWidth) (batch : Batch)
    (xs : List Command) :
    (readyTrace cfg b batch xs).isSome = true ↔
      batch.schedule.staged = false ∨ p.ids ≠ .linear := by
  simp [readyTrace, Batch.allowed]

def series (cfg : Config) (b : Impl p cfg.priceWidth) (batch : Batch) :
    List (List Command) → Report (Impl p cfg.priceWidth)
  | [] => ⟨[], some b⟩
  | span :: rest => (applyReady cfg b batch span).follow (fun next => series cfg next batch rest)

theorem apply_ready (cfg : Config) (b : Impl p cfg.priceWidth) (batch : Batch) (cs : List Command) :
    applyReady cfg b batch cs = runExec cfg b cs := dispatch_direct cfg b (plan_ok batch cs)

private theorem followed {σ : Type} (x : Report σ) (f g : σ → Report σ) :
    (x.follow f).follow g = x.follow (fun y => (f y).follow g) := by
  cases x with
  | mk es answer =>
    cases answer with
    | none => rfl
    | some y =>
      simp only [Report.follow]
      cases h : (f y).answer <;> simp [h, List.append_assoc]

theorem exec_append (cfg : Config) (b : Impl p cfg.priceWidth) (xs ys : List Command) :
    runExec cfg b (xs ++ ys) =
      (runExec cfg b xs).follow (fun next => runExec cfg next ys) := by
  induction xs generalizing b with
  | nil => simp [runExec, direct, dispatch, Execution.dispatch, Report.follow]
  | cons x xs ih =>
    simp only [runExec, direct, List.cons_append, List.map_cons, dispatch,
      Execution.report_apply, followed] at ih ⊢
    exact congrArg _ (funext ih)

theorem ready_partition (cfg : Config) (b : Impl p cfg.priceWidth) (batch : Batch)
    (spans : List (List Command)) :
    series cfg b batch spans = runExec cfg b spans.flatten := by
  induction spans generalizing b with
  | nil => rfl
  | cons span spans ih =>
    rw [series, apply_ready, List.flatten_cons, exec_append]
    exact congrArg _ (funext ih)

theorem run_refines (r : Rep cfg b s) (fits : ∀ c ∈ xs, Fits cfg c) :
    ∃ out, runExec cfg b xs = ⟨(run cfg s xs).2, some out⟩ ∧ Rep cfg out (run cfg s xs).1 := by
  induction xs generalizing b s with
  | nil => exact ⟨b, rfl, r⟩
  | cons c cs ih =>
    obtain ⟨mid, stepEq, post⟩ := exec_refines_step r (fits c (by simp))
    obtain ⟨out, tail, rep⟩ := ih post (fun x hx => fits x (by simp [hx]))
    unfold exec at stepEq
    unfold runExec direct hashOf dispatch at tail
    refine ⟨out, ?_, rep⟩
    simp only [runExec, direct, List.map_cons, dispatch, Execution.report_apply, executeWork,
      hashOf, stepEq, publish, Report.follow, tail, run, Outcome.events]

/-- On a legal C++ configuration the traced run has the exact planned
operations, live targets at issue time, the specified events and a represented
final book. Neither erasure nor an empty trace suffices for this statement. -/
theorem readyTrace_correct (r : Rep cfg b s) (batch : Batch) (ok : batch.allowed p.ids)
    (fits : ∀ c ∈ xs, Fits cfg c) :
    ∃ result out, readyTrace cfg b batch xs = some result ∧
      result.trace.map Access.work = plan batch xs ∧
      Execution.Safe (resolveHint cfg) (executeWork cfg) (Address.Safe cfg) b result.trace ∧
      result.report = ⟨(run cfg s xs).2, some out⟩ ∧ Rep cfg out (run cfg s xs).1 := by
  obtain ⟨out, report, post⟩ := run_refines r fits
  let result := Execution.dispatch (resolveHint cfg) (executeWork cfg) b (plan batch xs)
  have success : result.report = ⟨(run cfg s xs).2, some out⟩ :=
    (dispatch_direct cfg b (plan_ok batch xs)).trans report
  have complete : result.report.answer.isSome := by rw [success]; rfl
  exact ⟨result, out, if_pos ok, Execution.complete _ _ _ _ complete,
    prefetch_trace_safe r batch fits, success, post⟩

theorem ready_refines (r : Rep cfg b s) (batch : Batch) (spans : List (List Command))
    (fits : ∀ c ∈ spans.flatten, Fits cfg c) :
    ∃ out, series cfg b batch spans = ⟨(runReady cfg s spans).2, some out⟩ ∧
      Rep cfg out (runReady cfg s spans).1 := by
  rw [ready_partition, Mazesoba.ready_partition]
  exact run_refines r fits

end Mazesoba.Storage
