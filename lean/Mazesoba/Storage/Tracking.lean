import Mazesoba.Storage.WindowRefinement

/-! Adaptive state only observes the final quotes of a successful
command. The sample clock counts every success, including pauses.
A pending movement is serviced at most once per command. -/

namespace Mazesoba.Storage.Sliding

structure Settings where
  interval : Nat := 64
  confirmations : Nat := 3
  deriving Repr

structure Control where
  ticks : Nat := 0
  seen : Nat := 0
  right : Bool := false
  target : Option Nat := none
  deriving Repr, DecidableEq

def midpoint (bid ask : Nat) := bid + (ask - bid) / 2

def center (maxKey width mid : Nat) :=
  min (mid - width / 2) (maxKey - (width - 1))

def outside (f : Frame) (mid : Nat) : Bool :=
  mid < f.start + f.width / 4 || mid > f.start + (f.width - 1) - f.width / 4

def confirm (cfg : Settings) (f : Frame) (c : Control) (mid goal : Nat) : Control :=
  if !outside f mid || goal == f.start then {}
  else
    let right := decide (f.start < goal)
    let count := if right == c.right then c.seen + 1 else 1
    if count ≥ cfg.confirmations then {target := some goal}
    else {seen := count, right := right}

def sample (cfg : Settings) (maxKey : Nat) (f : Frame) (c : Control) (mid : Nat) : Control :=
  let goal := center maxKey f.width mid
  match c.target with
  | none => confirm cfg f c mid goal
  | some old =>
    if goal = f.start then {}
    else if (decide (old < f.start)) != (decide (goal < f.start)) then
      confirm cfg f {} mid goal
    else if max old goal - min old goal ≥ f.width / 4 then {target := some goal}
    else {target := some old}

def observe (cfg : Settings) (maxKey : Nat) (f : Frame) (c : Control)
    (quote : Option (Nat × Nat)) : Control :=
  let due := decide (c.ticks + 1 ≥ cfg.interval)
  let ticks := if due then 0 else c.ticks + 1
  match quote with
  | none => {ticks}
  | some (bid, ask) =>
    if f.width < 4 ∨ f.width / 4 < ask - bid then {ticks}
    else if due then sample cfg maxKey f c (midpoint bid ask)
    else {c with ticks}

def maintain (cfg : Settings) (maxKey : Nat) (f : Frame) (c : Control)
    (success : Bool) (quote : Option (Nat × Nat)) (keys : List Nat) : Frame × Control :=
  if !success then (f, c)
  else
    let next := observe cfg maxKey f c quote
    match next.target with
    | none => (f, next)
    | some t =>
      let after := step f t keys
      (after, if after.start = t then {ticks := next.ticks} else next)

variable {bid ask maxKey width mid : Nat} {f : Frame} {c : Control}
  {cfg : Settings} {quote : Option (Nat × Nat)} {keys : List Nat}

theorem midpoint_safe (lo : bid ≤ ask) (hi : ask ≤ maxKey) :
    midpoint bid ask = (bid + ask)/2 ∧ bid ≤ midpoint bid ask ∧ midpoint bid ask ≤ maxKey := by
  unfold midpoint; omega

theorem center_safe (valid : width - 1 ≤ maxKey) (mid : Nat) :
    center maxKey width mid + (width - 1) ≤ maxKey := by
  unfold center; omega

def Control.safe (maxKey width : Nat) (c : Control) :=
  ∀ t, c.target = some t → t + (width - 1) ≤ maxKey

theorem sample_safe (bound : f.width - 1 ≤ maxKey) (ok : c.safe maxKey f.width)
    (cfg : Settings) (mid : Nat) : (sample cfg maxKey f c mid).safe maxKey f.width := by
  have good := center_safe bound mid
  intro t ht
  unfold sample confirm at ht
  dsimp only at ht
  split at ht <;> repeat' split at ht
  all_goals simp only [reduceCtorEq, Option.some.injEq] at ht
  all_goals first | contradiction | exact ht ▸ good | subst t; apply ok; assumption

theorem observe_safe (bound : f.width - 1 ≤ maxKey) (ok : c.safe maxKey f.width)
    (cfg : Settings) (quote : Option (Nat × Nat)) :
    (observe cfg maxKey f c quote).safe maxKey f.width := by
  unfold observe
  dsimp only
  split <;> repeat' split
  all_goals first | exact ok | exact sample_safe (f := f) bound ok cfg _ | intro t ht; contradiction

theorem one_step (cfg : Settings) (maxKey : Nat) (f : Frame) (c : Control)
    (success : Bool) (quote : Option (Nat × Nat)) (keys : List Nat) :
    let after := (maintain cfg maxKey f c success quote keys).1
    after = f ∨ (success = true ∧ ∃ t, (observe cfg maxKey f c quote).target = some t ∧
      after = step f t keys) := by
  cases success
  · exact .inl rfl
  simp only [maintain, Bool.not_true, Bool.false_eq_true, if_false]
  cases h : (observe cfg maxKey f c quote).target with
  | none => exact .inl rfl
  | some t => exact .inr ⟨trivial, t, rfl, rfl⟩

theorem maintain_fits (valid : f.fits maxKey) (ok : c.safe maxKey f.width)
    (cfg : Settings) (success : Bool) (quote : Option (Nat × Nat)) (keys : List Nat) :
    let after := maintain cfg maxKey f c success quote keys
    after.1.fits maxKey ∧ after.2.safe maxKey after.1.width := by
  have last := valid.2.2
  have safe := observe_safe (f := f) (by omega) ok cfg quote
  cases success
  · exact ⟨valid, ok⟩
  simp only [maintain, Bool.not_true, Bool.false_eq_true, if_false]
  cases h : (observe cfg maxKey f c quote).target with
  | none => exact ⟨valid, safe⟩
  | some t =>
    refine ⟨step_fits valid (safe t h) keys, ?_⟩
    dsimp only
    split
    · intro k hk; contradiction
    have eq : (step f t keys).width = f.width := by
      unfold step
      split <;> repeat' split
      all_goals rfl
    rw [eq]
    exact safe

theorem pause (bad : quote = none ∨ f.width < 4 ∨
    ∃ b a, quote = some (b,a) ∧ f.width / 4 < a-b) :
    let next := maintain cfg maxKey f c true quote keys
    next.1 = f ∧ next.2.target = none ∧ next.2.seen = 0 := by
  rcases bad with rfl | narrow | ⟨b, a, rfl, wide⟩
  · exact ⟨rfl,rfl,rfl⟩
  · cases quote <;> simp [maintain, observe, narrow]
  simp [maintain, observe, wide]

theorem rejected (cfg : Settings) (maxKey : Nat) (f : Frame) (c : Control)
    (quote : Option (Nat × Nat)) (keys : List Nat) :
    maintain cfg maxKey f c false quote keys = (f,c) := rfl


/-- With no streak or pending target the fast path may skip the quotes
even if they disappear. A stale direction flag has no meaning at zero. -/
theorem idle {elapsed : Nat} (early : elapsed + 1 < cfg.interval)
    (f : Frame) (maxKey : Nat) (quote : Option (Nat × Nat)) (keys : List Nat) :
    maintain cfg maxKey f {ticks := elapsed} true quote keys =
      (f, {ticks := elapsed + 1}) := by
  cases quote with
  | none => simp [maintain, observe, Nat.not_le_of_gt early]
  | some p =>
    rcases p with ⟨bid, ask⟩
    by_cases stopped : f.width < 4 ∨ f.width / 4 < ask - bid
    all_goals simp [maintain, observe, stopped, Nat.not_le_of_gt early]

/-- The remaining-tick encoding can decrement without unsigned underflow.
Rearming on a due sample represents elapsed time zero. -/
theorem countdown {elapsed interval : Nat} (valid : elapsed < interval) :
    let left := interval - elapsed
    0 < left ∧ (left - 1 = 0 ↔ elapsed + 1 ≥ interval) ∧
      (if left - 1 = 0 then interval else left - 1) =
        interval - (if elapsed + 1 ≥ interval then 0 else elapsed + 1) := by
  dsimp only
  split <;> split <;> omega

theorem zero_width (empty : f.width = 0) (cfg : Settings) (c : Control)
    (maxKey : Nat) (success : Bool) (quote : Option (Nat × Nat)) (keys : List Nat) :
    (maintain cfg maxKey f c success quote keys).1 = f := by
  cases success
  · rfl
  exact (pause (cfg := cfg) (maxKey := maxKey) (c := c) (quote := quote)
    (keys := keys) (f := f) (.inr (.inl (by omega)))).1

/-- Compose the choice of zero or one migration with the representation
of the just-completed command. Reading either side sees its original best
row and the same logical orders, including the FIFO within each level. -/
theorem maintenance_refines {p : Policy} {config : Config} {s : Book}
    {b : Impl p config.priceWidth} {a : Locations} (r : Rep config b s)
    (ok : Aligned f a (liveKeys b)) (cut : f.head < f.width) (fit : f.width ≤ sentinel)
    (cfg : Settings) (maxKey : Nat) (c : Control) (success : Bool)
    (quote : Option (Nat × Nat)) (d : Side) :
    let next := (maintain cfg maxKey f c success quote (liveKeys b)).1
    let out := relocate f next a
    Aligned next out (liveKeys b) ∧
      (read next out (b.lane d).index.rows d).bind List.head? = (b.lane d).cache ∧
      visitSide b next out d = some (s.side d) ∧
      (crossings true f next (liveKeys b)).length ≤ 1 ∧
      (crossings false f next (liveKeys b)).length ≤ 1 := by
  have choice : ∃ t, (maintain cfg maxKey f c success quote (liveKeys b)).1 =
      step f t (liveKeys b) := by
    rcases one_step cfg maxKey f c success quote (liveKeys b) with same | ⟨_, t, _, eq⟩
    · exact ⟨f.start, by simp [same, step]⟩
    exact ⟨t, eq⟩
  obtain ⟨t, eq⟩ := choice
  rw [eq]
  exact ⟨relocate_ok cut ok t, migration_refines r ok cut fit t d⟩

end Mazesoba.Storage.Sliding
