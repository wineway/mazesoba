import Mazesoba.Storage.WindowReady
import Mazesoba.Storage.History

/-! The manual command boundary and snapshot recovery use the current
frame. A failed restore retains the previous compact tracker. -/

namespace Mazesoba.Storage.Sliding

variable {p : Policy} {cfg : Config} {s : Book} {f : Frame} {opts : Settings}
  {z : Tracked p cfg.priceWidth} {b : Impl (atFrame p f) cfg.priceWidth}

structure Movement where
  next : Frame
  reached : Bool
  entered : Nat
  left : Nat
  invalid : Bool
  deriving DecidableEq, Repr

def manual (limit : Nat) (f : Frame) (goal : Nat) (keys : List Nat) : Movement :=
  if f.width = 0 ∨ goal = f.start then ⟨f, decide (goal = f.start), 0, 0, false⟩
  else if limit < goal + (f.width - 1) then ⟨f, false, 0, 0, true⟩
  else
    let g := step f goal keys
    ⟨g, decide (g.start = goal), (crossings true f g keys).length,
      (crossings false f g keys).length, false⟩

theorem invalid_target {limit goal : Nat} (fit : f.fits limit)
    (overflow : limit < goal + (f.width - 1)) (keys : List Nat) :
    manual limit f goal keys = ⟨f, false, 0, 0, true⟩ := by
  obtain ⟨cut, _, bound⟩ := fit
  rw [manual, if_neg (by omega), if_pos overflow]

theorem manual_refines (r : Rep cfg b s) (hybrid : p.hybrid = true)
    (valid : f.width = 0 ∨ f.fits (2^cfg.priceWidth.bits - 1)) (goal : Nat) :
    let limit := 2^cfg.priceWidth.bits - 1
    let result := manual limit f goal (liveKeys b)
    result.entered ≤ 1 ∧ result.left ≤ 1 ∧
      (result.next.width = 0 ∨ result.next.fits limit) ∧
      ∃ next, reframe cfg p f result.next b = some next ∧ Rep cfg next s := by
  intro limit
  by_cases stay : f.width = 0 ∨ goal = f.start
  · rw [manual, if_pos stay]
    exact ⟨Nat.zero_le _, Nat.zero_le _, valid, b, reframe_same _, r⟩
  have fit := valid.resolve_left (fun eq => stay (.inl eq))
  by_cases overflow : limit < goal + (f.width - 1)
  · rw [invalid_target fit overflow]
    exact ⟨Nat.zero_le _, Nat.zero_le _, valid, b, reframe_same _, r⟩
  have bound := Nat.le_of_not_gt overflow
  rw [manual, if_neg stay, if_neg overflow]
  exact ⟨one_each fit.1 (unique_keys r) goal true, one_each fit.1 (unique_keys r) goal false,
    .inr (step_fits fit bound _), reframe_step r hybrid fit bound⟩

/-- Capture after a step and execute an arbitrary suffix against the
new bounds. Both observations agree with skipping manual maintenance. -/
theorem manual_continue (r : Rep cfg b s) (hybrid : p.hybrid = true)
    (valid : f.width = 0 ∨ f.fits (2^cfg.priceWidth.bits - 1)) (goal : Nat)
    {xs : List Command} (fits : ∀ c ∈ xs, Fits cfg c) :
    let result := manual (2^cfg.priceWidth.bits - 1) f goal (liveKeys b)
    ∃ next out, reframe cfg p f result.next b = some next ∧
      Impl.snapshot cfg next = some (capture cfg s) ∧
      runExec cfg next xs = ⟨(run cfg s xs).2, some out⟩ ∧ Rep cfg out (run cfg s xs).1 := by
  obtain ⟨_, _, _, next, moved, rep⟩ := manual_refines r hybrid valid goal
  obtain ⟨out, done, post⟩ := run_refines rep fits
  exact ⟨next, out, moved, (observe_rep rep).capture, done, post⟩

def restoreTracked (cfg : Config) (opts : Settings) (z : Tracked p cfg.priceWidth)
    (snap : Snapshot) : Option (SnapshotError × Tracked p cfg.priceWidth) := do
  let (code, out) ← Storage.restore cfg z.book snap
  let tracker := if code = .none then Tracker.start opts else z.tracker
  return (code, ⟨z.frame, out, tracker⟩)

theorem restore_tracked (r : Rep cfg z.book s) (valid : z.OK cfg opts) (snap : Snapshot) :
    let result := Mazesoba.restore cfg s snap
    ∃ next, restoreTracked cfg opts z snap = some (result.1, next) ∧
      Rep cfg next.book result.2 ∧ next.OK cfg opts ∧ next.frame = z.frame ∧
      next.tracker = if result.1 = .none then Tracker.start opts else z.tracker := by
  obtain ⟨out, restored, post⟩ := restore_refines r snap
  intro result
  let tracker := if result.1 = .none then Tracker.start opts else z.tracker
  refine ⟨⟨z.frame, out, tracker⟩, ?_, post, ?_, rfl, rfl⟩
  · rw [restoreTracked, restored]
    rfl
  by_cases good : result.1 = .none
  · have start := Tracker.start_ok (Nat.lt_of_lt_of_le valid.2.1.1 valid.2.1.2.1)
      valid.2.1.2.2.1 z.frame
    simp only [tracker, if_pos good, Tracked.OK, Tracked.state, start.2]
    refine ⟨valid.1, start.1, ?_⟩
    rcases valid.2.2 with zero | ⟨fit, _⟩
    · exact .inl zero
    exact .inr ⟨fit, by simp [Control.safe]⟩
  simp only [tracker, if_neg good]
  exact valid

theorem rollback_tracked (r : Rep cfg z.book s) (valid : z.OK cfg opts) (snap : Snapshot)
    (failed : (Mazesoba.restore cfg s snap).1 ≠ .none) :
    ∃ next, restoreTracked cfg opts z snap = some ((Mazesoba.restore cfg s snap).1, next) ∧
      Rep cfg next.book s ∧ next.OK cfg opts ∧ next.frame = z.frame ∧ next.tracker = z.tracker := by
  obtain ⟨next, restored, post, ok, frame, clock⟩ := restore_tracked r valid snap
  rw [restore_failure_unchanged cfg s snap failed] at post
  exact ⟨next, restored, post, ok, frame, clock.trans (if_neg failed)⟩

/-- The source can use a tree-only, fixed or previously moved index.
The destination keeps its own bounds and head. -/
theorem migrate_tracked {q : Policy} {old : Impl q cfg.priceWidth}
    (src : Rep cfg old s) (dst : Rep cfg z.book empty) (valid : z.OK cfg opts) :
    ∃ snap next, Impl.snapshot cfg old = some snap ∧
      restoreTracked cfg opts z snap = some (.none, next) ∧
      Rep cfg next.book s ∧ next.OK cfg opts ∧ next.frame = z.frame ∧
      next.tracker = Tracker.start opts := by
  obtain ⟨next, restored, post, ok, frame, clock⟩ := restore_tracked dst valid (capture cfg s)
  rw [restore_capture src.wf] at restored post clock
  exact ⟨_, next, (observe_rep src).capture, restored, post, ok, frame, clock.trans (if_pos rfl)⟩

/-- Any pair of adaptive policies and batch schedules can exchange the
logical snapshot. The two suffixes can have different physical windows
and sampling phases. Their events and all public observations agree. -/
theorem tracked_restart {q : Policy} {dst : Tracked q cfg.priceWidth} {other : Settings}
    (r : Rep cfg z.book s) (valid : z.OK cfg opts)
    (dest : Rep cfg dst.book empty) (ready : dst.OK cfg other)
    (first second : Batch) (pre post : List (List Command))
    (fits : ∀ c ∈ pre.flatten ++ post.flatten, Fits cfg c) :
    let a := run cfg s pre.flatten
    let b := run cfg a.1 post.flatten
    let joined := (b.1, a.2 ++ b.2)
    ∃ src snap loaded uninterrupted out,
      dispatchTracked cfg opts z (pre.flatMap (plan first)) = ⟨a.2, some src⟩ ∧
      Impl.snapshot cfg src.book = some snap ∧
      restoreTracked cfg other dst snap = some (.none, loaded) ∧
      loaded.frame = dst.frame ∧ loaded.tracker = Tracker.start other ∧
      dispatchTracked cfg opts src (post.flatMap (plan first)) = ⟨b.2, some uninterrupted⟩ ∧
      dispatchTracked cfg other loaded (post.flatMap (plan second)) = ⟨b.2, some out⟩ ∧
      Rep cfg uninterrupted.book b.1 ∧ Rep cfg out.book b.1 ∧
      Observes cfg uninterrupted.book b.1 ∧ Observes cfg out.book b.1 ∧
      uninterrupted.OK cfg opts ∧ out.OK cfg other ∧
      resultCount joined.2 = (pre.flatten ++ post.flatten).length ∧
      (∀ obs, History cfg s (pre.flatten ++ post.flatten) obs ↔ joined = obs) ∧
      joined = Words.wRun (Words.encodeBook cfg s)
        ((pre.flatten ++ post.flatten).map (Words.encodeCommand cfg)) := by
  have left : ∀ c ∈ pre.flatten, Fits cfg c := fun c hc => fits c (List.mem_append_left _ hc)
  have right : ∀ c ∈ post.flatten, Fits cfg c := fun c hc => fits c (List.mem_append_right _ hc)
  obtain ⟨src, ran, rep, ok, _⟩ := tracked_refines r valid left
  obtain ⟨snap, loaded, saved, restored, back, good, same, reset⟩ := migrate_tracked rep dest ready
  obtain ⟨uninterrupted, continued, orig, clock, _⟩ := tracked_refines rep ok right
  obtain ⟨out, resumed, target, newClock, _⟩ := tracked_refines back good right
  have count := exactly_one_result cfg s (pre.flatten ++ post.flatten)
  have history := (log_correct r.wf fits).2
  have words := Words.encoded_run r.wf fits
  rw [run_append] at count history words
  simp only [tracked_partition]
  exact ⟨src, snap, loaded, uninterrupted, out, ran, saved, restored, same, reset,
    continued, resumed, orig, target, observe_rep orig, observe_rep target, clock,
    newClock, count, history, words.symm⟩

end Mazesoba.Storage.Sliding
