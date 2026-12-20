import Mazesoba.Storage.WindowProjection
import Mazesoba.Storage.TrackingState
import Mazesoba.Storage.Ready

/-! Apply the tracker to the successful result of the storage interpreter,
once for all fills. Compare an arbitrary schedule of prepared hashes with
direct execution and with the midpoint and prices of the logical book. -/

namespace Mazesoba.Storage.Sliding

variable {p : Policy} {cfg : Config} {s : Book} {b : Impl p cfg.priceWidth}
  {tasks : List Work} {xs : List Command}

private theorem lower_bound (f : Frame) (right : Bool) (limit bound : Nat) (keys : List Nat) :
    bound ≤ travel f right limit keys ↔
      bound ≤ limit ∧ ∀ k ∈ keys, bound ≤ event f right limit k := by
  induction keys with
  | nil => simp [travel]
  | cons k keys ih =>
    change bound ≤ min (event f right limit k) (travel f right limit keys) ↔ _
    simp [Nat.le_min, ih, and_left_comm, and_assoc]

def orderPrices (state : Book) := prices (state.side .buy) ++ prices (state.side .sell)

/-- An order-by-order scan may contain repeats. The level index supplies
the same limiting event in either direction. -/
theorem prices_step (r : Rep cfg b s) (f : Frame) (goal : Nat) :
    step f goal (liveKeys b) = step f goal (orderPrices s) := by
  have same (k : Nat) : k ∈ liveKeys b ↔ k ∈ orderPrices s := by
    change k ∈ Rows.keys ((b.lane .buy).index.rows ++ (b.lane .sell).index.rows) ↔ _
    rw [Rows.keys, List.map_append, List.mem_append, orderPrices, List.mem_append]
    exact or_congr ((r.lane .buy).covered k) ((r.lane .sell).covered k)
  have distance (right : Bool) (limit : Nat) :
      travel f right limit (liveKeys b) = travel f right limit (orderPrices s) := by
    have eq (x : Nat) : x ≤ travel f right limit (liveKeys b) ↔
        x ≤ travel f right limit (orderPrices s) := by
      simp only [lower_bound, same]
    exact Nat.le_antisymm ((eq _).mp (Nat.le_refl _)) ((eq _).mpr (Nat.le_refl _))
  simp only [step, distance]

def quotes (best : Side → Option Price) : Option (Nat × Nat) := do
  let bid ← best .buy
  let ask ← best .sell
  return (bid.val, ask.val)

def success (result : Result) := result.code == .accepted || result.code == .cancelled

def reference (cfg : Config) (opts : Settings) (book : Book) (state : Frame × Control) :
    List Command → Frame × Control
  | [] => state
  | c :: rest =>
    let out := Mazesoba.step cfg book c
    let next := maintain opts (2^cfg.priceWidth.bits - 1) state.1 state.2 (success out.result)
      (quotes out.book.best) (orderPrices out.book)
    reference cfg opts out.book next rest

structure Tracked (p : Policy) (w : Width) where
  frame : Frame
  book : Impl (atFrame p frame) w
  tracker : Tracker

variable {z : Tracked p cfg.priceWidth} {opts : Settings}

def Tracked.state {w : Width} (z : Tracked p w) (opts : Settings) :=
  (z.frame, Tracker.decode opts z.frame z.tracker)

def Bounded (limit : Nat) (state : Frame × Control) :=
  state.1.width = 0 ∨ state.1.fits limit ∧ state.2.safe limit state.1.width

def Tracked.OK (cfg : Config) (opts : Settings) (z : Tracked p cfg.priceWidth) :=
  p.hybrid = true ∧ Tracker.OK opts z.frame z.tracker ∧
    Bounded (2^cfg.priceWidth.bits - 1) (z.state opts)

/-- The initial view can use the original index without any edits. -/
def beginTracking {w : Width} (book : Impl p w) (opts : Settings) : Tracked p w :=
  ⟨initial p, book, Tracker.start opts⟩

theorem begin_ok (r : Rep cfg b s) (hybrid : p.hybrid = true)
    (clock : 0 < opts.interval) (positive : 0 < opts.confirmations) :
    (beginTracking b opts).OK cfg opts ∧ Rep cfg (beginTracking b opts).book s := by
  refine ⟨⟨hybrid, (Tracker.start_ok clock positive _).1, ?_⟩, r⟩
  by_cases empty : p.width = 0
  · exact .inl empty
  have valid := r.policy
  have large : 0 < p.width := by omega
  have bound := valid.2.2.2.1 large
  refine .inr ⟨⟨large, valid.2.2.1, Nat.le_sub_one_of_lt bound⟩, ?_⟩
  simp [Control.safe, Tracked.state, beginTracking, Tracker.decode, Tracker.start,
    Nat.ne_of_lt positive]

/-- Each successful sample can change the policy's current start. The
next command uses its own post-move representation and range checks. -/
theorem reframe_maintain {f : Frame} {c : Control} {b : Impl (atFrame p f) cfg.priceWidth}
    (r : Rep cfg b s) (hybrid : p.hybrid = true)
    (bounded : Bounded (2^cfg.priceWidth.bits - 1) (f, c)) (opts : Settings)
    (accepted : Bool) (quote : Option (Nat × Nat)) :
    let limit := 2^cfg.priceWidth.bits - 1
    let state := maintain opts limit f c accepted quote (liveKeys b)
    Bounded limit state ∧
      ∃ next, reframe cfg p f state.1 b = some next ∧ Rep cfg next s := by
  intro limit state
  have unchanged (g : Frame) (same : g = f) :
      ∃ next, reframe cfg p f g b = some next ∧ Rep cfg next s := by
    subst g
    exact ⟨b, reframe_same _, r⟩
  rcases bounded with empty | ⟨fit, safe⟩
  · have same : state.1 = f := zero_width empty opts c limit accepted quote (liveKeys b)
    exact ⟨.inl (by rw [same]; exact empty), unchanged _ same⟩
  refine ⟨.inr (maintain_fits fit safe opts accepted quote (liveKeys b)), ?_⟩
  rcases one_step opts limit f c accepted quote (liveKeys b) with eq | ⟨_, goal, pending, eq⟩
  · exact unchanged _ eq
  have within : f.width - 1 ≤ limit :=
    Nat.le_trans (Nat.le_add_left _ _) fit.2.2
  have valid := observe_safe (f := f) within safe opts quote goal pending
  change ∃ next, reframe cfg p f (maintain opts limit f c accepted quote (liveKeys b)).1 b =
    some next ∧ Rep cfg next s
  rw [eq]
  exact reframe_step r hybrid fit valid

def completed (cfg : Config) (opts : Settings) (z : Tracked p cfg.priceWidth)
    (book : Impl (atFrame p z.frame) cfg.priceWidth) (result : Result) :
    Option (Tracked p cfg.priceWidth) := do
  let next := Tracker.complete opts (2^cfg.priceWidth.bits - 1) z.frame z.tracker
    (success result) (quotes book.best) (liveKeys book)
  let nextBook ← reframe cfg p z.frame next.1 book
  return ⟨next.1, nextBook, next.2⟩

theorem completed_eq {b : Impl (atFrame p z.frame) cfg.priceWidth}
    (r : Rep cfg b s) (valid : z.OK cfg opts) (result : Result) :
    ∃ out, completed cfg opts z b result = some out ∧ Rep cfg out.book s ∧
      out.OK cfg opts ∧ out.state opts =
        maintain opts (2^cfg.priceWidth.bits - 1) z.frame (z.state opts).2 (success result)
          (quotes s.best) (orderPrices s) := by
  let limit := 2^cfg.priceWidth.bits - 1
  let next := Tracker.complete opts limit z.frame z.tracker (success result)
    (quotes b.best) (liveKeys b)
  have h := Tracker.complete_eq valid.2.1 limit (success result) (quotes b.best) (liveKeys b)
  have same : (next.1, Tracker.decode opts next.1 next.2) =
      maintain opts limit z.frame (z.state opts).2 (success result) (quotes b.best) (liveKeys b) :=
    h.2
  have ok := reframe_maintain (p := p) (f := z.frame) (c := (z.state opts).2)
    r valid.1 valid.2.2 opts (success result) (quotes b.best)
  change Bounded limit (maintain opts limit z.frame (z.state opts).2 (success result)
    (quotes b.best) (liveKeys b)) ∧ _ at ok
  rw [← same] at ok
  obtain ⟨bounds, out, projected, rep⟩ := ok
  refine ⟨⟨next.1, out, next.2⟩, ?_, rep, ⟨valid.1, h.1, bounds⟩, same.trans ?_⟩
  · simp only [completed, next, limit, Option.bind_eq_bind] at projected ⊢
    rw [projected]
    rfl
  have equal : b.best = s.best := funext (observe_rep r).best
  simp only [limit, maintain, equal, prices_step r]

/-- A hash hint cannot advance the sampling clock. Only a completed reply
can publish a result and continue with its new tracker. -/
def trackedReply (cfg : Config) (opts : Settings) (z : Tracked p cfg.priceWidth)
    (reply : Reply (atFrame p z.frame) cfg.priceWidth) : Report (Tracked p cfg.priceWidth) :=
  let trades := reply.trades.map Event.trade
  match reply.answer with
  | none => ⟨trades, none⟩
  | some (book, result) =>
    ⟨trades ++ [.result result], completed cfg opts z book result⟩

def trackedHint (cfg : Config) (z : Tracked p cfg.priceWidth) :=
  resolveHint cfg z.book

def trackedWork (cfg : Config) (opts : Settings) (z : Tracked p cfg.priceWidth)
    (c : Command) (h : Nat) :=
  trackedReply cfg opts z (execHash cfg z.book c h)

def dispatchTracked (cfg : Config) (opts : Settings) (z : Tracked p cfg.priceWidth)
    (tasks : List Work) :=
  (Execution.dispatch (trackedHint cfg) (trackedWork cfg opts) z tasks).report

theorem tracked_direct (cfg : Config) (opts : Settings) (z : Tracked p cfg.priceWidth)
    (well : Prepared tasks xs) :
    dispatchTracked cfg opts z tasks = dispatchTracked cfg opts z (direct xs) :=
  Execution.erase _ _ z well

theorem tracked_prefetch_safe (r : Rep cfg z.book s) (valid : z.OK cfg opts)
    (well : Prepared tasks xs) (fits : ∀ c ∈ xs, Fits cfg c) :
    Execution.Safe (trackedHint cfg) (trackedWork cfg opts)
      (fun state => Address.Safe cfg state.book) z
      (Execution.dispatch (trackedHint cfg) (trackedWork cfg opts) z tasks).trace := by
  apply Execution.dispatch_safe _ _ _
    (fun state => state.OK cfg opts ∧ ∃ book, Rep cfg state.book book)
    ⟨valid, s, r⟩ _ _ well fits
  · rintro state ⟨_, _, rep⟩ op
    exact resolveHint_safe rep op
  · rintro state ⟨ok, logical, rep⟩ c fit
    obtain ⟨book, result, post⟩ := exec_refines_step rep fit
    obtain ⟨next, moved, after, good, _⟩ :=
      completed_eq (z := state) post ok (Mazesoba.step cfg logical c).result
    unfold exec at result
    exact ⟨next, by simp [trackedWork, hashOf, result, trackedReply, moved], good, _, after⟩

/-- The entire result and trade stream, stored book and compact tracker
are identical for every partition, even with empty and short spans. -/
theorem tracked_partition (cfg : Config) (opts : Settings) (z : Tracked p cfg.priceWidth)
    (batch : Batch) (spans : List (List Command)) :
    dispatchTracked cfg opts z (spans.flatMap (plan batch)) =
      dispatchTracked cfg opts z (direct spans.flatten) := by
  apply tracked_direct
  induction spans with
  | nil => exact .nil
  | cons span rest ih => exact (plan_ok batch span).append ih

theorem tracked_refines (r : Rep cfg z.book s) (valid : z.OK cfg opts)
    (fits : ∀ c ∈ xs, Fits cfg c) :
    ∃ out, dispatchTracked cfg opts z (direct xs) = ⟨(run cfg s xs).2, some out⟩ ∧
      Rep cfg out.book (run cfg s xs).1 ∧ out.OK cfg opts ∧
      out.state opts = reference cfg opts s (z.state opts) xs := by
  induction xs generalizing z s with
  | nil => exact ⟨z, rfl, r, valid, rfl⟩
  | cons c cs ih =>
    obtain ⟨book, result, post⟩ := exec_refines_step r (fits c List.mem_cons_self)
    obtain ⟨mid, moved, post, good, tracked⟩ := completed_eq (z := z) post valid (Mazesoba.step cfg s c).result
    obtain ⟨out, tail, rep, clock, final⟩ := ih
      (z := mid) post good
      (fun x hx => fits x (List.mem_cons_of_mem _ hx))
    refine ⟨out, ?_, rep, clock, ?_⟩
    · unfold exec at result
      unfold direct hashOf dispatchTracked at tail
      simp only [direct, List.map_cons, dispatchTracked, Execution.report_apply, trackedWork, hashOf,
        result, trackedReply, moved, Report.follow, tail, run, Outcome.events]
    rw [final, tracked]
    rfl

end Mazesoba.Storage.Sliding
