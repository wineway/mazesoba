import Mazesoba.Storage.Tracking

/-! The tracker stores one price, the number of confirmations and a
countdown. The same price encodes either a direction or a live target.
Decode this representation into the explicit clock and optional target. -/

namespace Mazesoba.Storage.Sliding

structure Tracker where
  remaining : Nat
  seen : Nat
  saved : Nat
  deriving Repr, DecidableEq

namespace Tracker

variable {cfg : Settings} {f : Frame} {t : Tracker} {maxKey mid goal : Nat}

def OK (cfg : Settings) (f : Frame) (t : Tracker) :=
  0 < t.remaining ∧ t.remaining ≤ cfg.interval ∧ 0 < cfg.confirmations ∧
    t.seen ≤ cfg.confirmations ∧ (t.seen ≠ 0 → t.saved ≠ f.start)

def start (cfg : Settings) : Tracker := ⟨cfg.interval, 0, 0⟩

def decode (cfg : Settings) (f : Frame) (t : Tracker) : Control :=
  let ticks := cfg.interval - t.remaining
  if t.seen = cfg.confirmations then {ticks, target := some t.saved}
  else if t.seen = 0 then {ticks}
  else {ticks, seen := t.seen, right := decide (f.start < t.saved)}

def update (cfg : Settings) (f : Frame) (t : Tracker) (mid goal : Nat) : Tracker :=
  let stop := Tracker.mk cfg.interval 0 t.saved
  if goal = f.start then stop
  else
    let same := decide (f.start < goal) == decide (f.start < t.saved)
    if t.seen = cfg.confirmations ∧ same then
      let price := if max goal t.saved - min goal t.saved ≥ f.width / 4 then goal else t.saved
      ⟨cfg.interval, t.seen, price⟩
    else if !outside f mid then stop
    else ⟨cfg.interval, (if same then t.seen else 0) + 1, goal⟩

def tick (cfg : Settings) (maxKey : Nat) (f : Frame) (t : Tracker)
    (quote : Option (Nat × Nat)) :=
  let left := t.remaining - 1
  let armed := if left = 0 then cfg.interval else left
  if left ≠ 0 ∧ t.seen = 0 then {t with remaining := left}
  else
    let pause := Tracker.mk armed 0 t.saved
    match quote with
    | none => pause
    | some (bid, ask) =>
      if f.width / 4 = 0 ∨ ask - bid > f.width / 4 then pause
      else if left ≠ 0 then {t with remaining := left}
      else
        let m := midpoint bid ask
        update cfg f t m (center maxKey f.width m)

theorem start_ok (clock : 0 < cfg.interval) (positive : 0 < cfg.confirmations) (f : Frame) :
    OK cfg f (start cfg) ∧ decode cfg f (start cfg) = {} := by
  simp [OK, start, decode, clock, positive, Nat.ne_of_lt positive]

theorem update_ok (valid : OK cfg f t) (mid goal : Nat) :
    OK cfg f (update cfg f t mid goal) := by
  rcases valid with ⟨clock, bound, positive, count, price⟩
  unfold update
  dsimp only
  split <;> repeat' split
  all_goals simp [OK] at * <;> omega

private theorem rise {n : Nat} (cap : n < cfg.confirmations) (g : Nat) (f : Frame) :
    decode cfg f ⟨cfg.interval, n + 1, g⟩ =
      if n + 1 ≥ cfg.confirmations then {target := some g}
      else {seen := n + 1, right := decide (f.start < g)} := by
  simp [decode, show n + 1 = cfg.confirmations ↔ n + 1 ≥ cfg.confirmations by omega]

theorem sample_eq (valid : OK cfg f t) (maxKey mid : Nat) :
    decode cfg f (update cfg f t mid (center maxKey f.width mid)) =
      sample cfg maxKey f (decode cfg f t) mid := by
  have pos := valid.2.2.1
  have le := valid.2.2.2.1
  have ne := valid.2.2.2.2
  have stop : decode cfg f ⟨cfg.interval, 0, t.saved⟩ = {} := by
    simp [decode, Nat.ne_of_lt pos]
  unfold sample
  generalize center maxKey f.width mid = g
  by_cases eq : g = f.start
  · simp [update, eq, stop, confirm]
    split <;> simp [confirm]
  have diff (h : t.seen ≠ 0) :
      (decide (t.saved < f.start) != decide (g < f.start)) =
        !(decide (f.start < g) == decide (f.start < t.saved)) := by
    have := ne h
    by_cases l : f.start < g <;> by_cases r : f.start < t.saved <;>
      simp [l, r] <;> omega
  have first := rise pos g f
  by_cases pending : t.seen = cfg.confirmations
  · have nz : t.seen ≠ 0 := by omega
    have target : decode cfg f t = {ticks := cfg.interval - t.remaining, target := some t.saved} := by
      simp [decode, pending]
    simp only [update, target, pending, eq, if_false, diff nz, true_and]
    cases same : decide (f.start < g) == decide (f.start < t.saved)
    · cases over : outside f mid <;> simp [stop, first, confirm, eq, over]
    simp [decode]
    rw [Nat.max_comm g t.saved, Nat.min_comm g t.saved]
    split <;> rfl
  have count : t.seen < cfg.confirmations := by omega
  by_cases empty : t.seen = 0
  · have idle : decode cfg f t = {ticks := cfg.interval - t.remaining} := by
      simp [decode, pending, empty, Nat.ne_of_lt pos]
    cases over : outside f mid <;>
      simp [idle, update, confirm, eq, empty, Nat.ne_of_lt pos, over, stop, first]
  have streak : decode cfg f t =
      {ticks := cfg.interval - t.remaining, seen := t.seen, right := decide (f.start < t.saved)} := by
    simp [decode, pending, empty]
  simp only [streak, update, pending, eq, if_false, false_and, confirm, beq_eq_false_iff_ne.mpr eq,
    Bool.or_false]
  cases same : decide (f.start < g) == decide (f.start < t.saved) <;>
    cases over : outside f mid <;> simp [stop, rise count, first]

theorem tick_ok (valid : OK cfg f t) (maxKey : Nat) (quote : Option (Nat × Nat)) :
    OK cfg f (tick cfg maxKey f t quote) := by
  have sample := update_ok valid
  rcases valid with ⟨clock, bound, positive, count, price⟩
  unfold tick
  dsimp only
  split <;> repeat' split
  all_goals first | exact sample _ _ | simp [OK] at * <;> omega

theorem decode_ticks (cfg : Settings) (f : Frame) (t : Tracker) :
    (decode cfg f t).ticks = cfg.interval - t.remaining := by
  unfold decode
  split <;> repeat' split
  all_goals rfl

theorem tick_eq (valid : OK cfg f t) (maxKey : Nat) (quote : Option (Nat × Nat)) :
    decode cfg f (tick cfg maxKey f t quote) = observe cfg maxKey f (decode cfg f t) quote := by
  have lt := valid.1
  have le := valid.2.1
  have pos := valid.2.2.1
  have same : cfg.interval - t.remaining + 1 ≥ cfg.interval ↔ t.remaining - 1 = 0 := by omega
  have advance : cfg.interval - (t.remaining - 1) = cfg.interval - t.remaining + 1 := by omega
  have stop (n : Nat) : decode cfg f ⟨n, 0, t.saved⟩ = {ticks := cfg.interval - n} := by
    simp [decode, Nat.ne_of_lt pos]
  have change : decode cfg f {t with remaining := t.remaining - 1} =
      {decode cfg f t with ticks := cfg.interval - t.remaining + 1} := by
    simp [decode, advance]
    split <;> repeat' split
    all_goals rfl
  have narrow : f.width / 4 = 0 ↔ f.width < 4 := by omega
  simp only [tick, observe, decode_ticks, same, narrow, gt_iff_lt]
  by_cases due : t.remaining - 1 = 0
  · cases quote with
    | none => simp [due, stop]
    | some pair =>
      obtain ⟨bid, ask⟩ := pair
      by_cases pause : f.width < 4 ∨ f.width / 4 < ask - bid
      all_goals simp [due, pause, stop, sample_eq valid]
  by_cases idle : t.seen = 0
  · have clear : decode cfg f t = {ticks := cfg.interval - t.remaining} := by
      simp [decode, idle, Nat.ne_of_lt pos]
    cases quote with
    | none => simp [due, idle, stop, advance, clear]
    | some pair =>
      obtain ⟨bid, ask⟩ := pair
      by_cases pause : f.width < 4 ∨ f.width / 4 < ask - bid
      all_goals simp [due, idle, stop, advance, clear, pause]
  cases quote with
  | none => simp [due, idle, stop, advance]
  | some pair =>
    obtain ⟨bid, ask⟩ := pair
    by_cases pause : f.width < 4 ∨ f.width / 4 < ask - bid
    all_goals simp [due, idle, change, pause, stop, advance]

def complete (cfg : Settings) (maxKey : Nat) (f : Frame) (t : Tracker)
    (success : Bool) (quote : Option (Nat × Nat)) (keys : List Nat) : Frame × Tracker :=
  if !success then (f, t)
  else
    let next := tick cfg maxKey f t quote
    if next.seen = cfg.confirmations then
      let g := step f next.saved keys
      (g, if g.start = next.saved then {next with seen := 0} else next)
    else (f, next)

/-- The compact tracker represents the explicit state before and after
each completed command. A rejected command does not consume a tick. -/
theorem complete_eq (valid : OK cfg f t) (maxKey : Nat) (success : Bool)
    (quote : Option (Nat × Nat)) (keys : List Nat) :
    let (g, u) := complete cfg maxKey f t success quote keys
    OK cfg g u ∧ (g, decode cfg g u) = maintain cfg maxKey f (decode cfg f t) success quote keys := by
  cases success
  · exact ⟨valid, rfl⟩
  have next := tick_ok valid maxKey quote
  simp only [complete, maintain, Bool.not_true, Bool.false_eq_true, if_false,
    ← tick_eq valid maxKey quote]
  generalize tick cfg maxKey f t quote = u at *
  by_cases pending : u.seen = cfg.confirmations
  · rw [if_pos pending]
    have decoded (frame : Frame) :
        decode cfg frame u = {ticks := cfg.interval - u.remaining, target := some u.saved} := by
      simp [decode, pending]
    rw [decoded]
    have pos := next.2.2.1
    by_cases arrival : (step f u.saved keys).start = u.saved
    · simp [arrival, OK, decode, next.1, next.2.1, pos, Nat.ne_of_lt pos]
    simp [arrival, decoded]
    exact ⟨next.1, next.2.1, pos, next.2.2.2.1, fun _ => Ne.symm arrival⟩
  have quiet : (decode cfg f u).target = none := by
    simp only [decode, pending, if_false]
    split <;> rfl
  simp [pending, quiet, next]

end Tracker
end Mazesoba.Storage.Sliding
