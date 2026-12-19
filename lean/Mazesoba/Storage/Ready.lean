import Mazesoba.Storage.Schedule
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

def prefetch (p : IdPolicy) (n hash : Nat) :=
  hash &&& (p.groups n - 1)

theorem prefetch_safe (p : IdPolicy) (n hash : Nat) :
    prefetch p n hash = hash % p.groups n ∧ prefetch p n hash < p.groups n := by
  obtain ⟨k, eq⟩ := p.pow n
  rw [prefetch, eq, Nat.and_two_pow_sub_one_eq_mod]
  exact ⟨rfl, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩

def dispatch (cfg : Config) (b : Impl p cfg.priceWidth) :
    List Work → Report (Impl p cfg.priceWidth)
  | [] => ⟨[], some b⟩
  | .fault :: _ => ⟨[], none⟩
  | .hint hash :: rest =>
    if prefetch p.ids cfg.capacity hash < p.ids.groups cfg.capacity then dispatch cfg b rest
    else ⟨[], none⟩
  | .apply c hash :: rest =>
    (publish (execHash cfg b c hash)).follow (fun next => dispatch cfg next rest)

/-- Removing hints and using scalar hashes preserves even the exact final
storage state and the emitted prefix of a hypothetical fault. -/
theorem dispatch_direct (cfg : Config) (b : Impl p cfg.priceWidth)
    (well : Prepared tasks xs) : dispatch cfg b tasks = dispatch cfg b (direct xs) := by
  induction well generalizing b with
  | nil => rfl
  | hint hash _ ih => rw [dispatch, if_pos (prefetch_safe ..).2, ih]
  | apply c _ ih =>
    rw [dispatch, direct, List.map_cons, dispatch]
    exact congrArg _ (funext ih)

def runExec (cfg : Config) (b : Impl p cfg.priceWidth) (xs : List Command) :=
  dispatch cfg b (direct xs)

def applyReady (cfg : Config) (b : Impl p cfg.priceWidth) (batch : Batch) (xs : List Command) :=
  dispatch cfg b (plan batch xs)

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
  | nil => simp [runExec, direct, dispatch, Report.follow]
  | cons x xs ih =>
    simp only [runExec, direct, List.cons_append, List.map_cons, dispatch, followed] at ih ⊢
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
    unfold runExec direct hashOf at tail
    refine ⟨out, ?_, rep⟩
    simp only [runExec, direct, List.map_cons, dispatch, hashOf, stepEq, publish,
      Report.follow, tail, run, Outcome.events]

theorem ready_refines (r : Rep cfg b s) (batch : Batch) (spans : List (List Command))
    (fits : ∀ c ∈ spans.flatten, Fits cfg c) :
    ∃ out, series cfg b batch spans = ⟨(runReady cfg s spans).2, some out⟩ ∧
      Rep cfg out (runReady cfg s spans).1 := by
  rw [ready_partition, Mazesoba.ready_partition]
  exact run_refines r fits

end Mazesoba.Storage
