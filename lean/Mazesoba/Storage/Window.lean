import Mazesoba.Storage.Price

/-! Movement of a single shared window. Keys include both sides. An
unbounded integer is used for the mathematical exclusive right endpoint,
which may be one above the largest machine price. -/

namespace Mazesoba.Storage.Sliding

structure Frame where
  start : Nat
  width : Nat
  head : Nat
  deriving Repr, DecidableEq

inductive Place where
  | low | cell (i : Nat) | high
  deriving Repr, DecidableEq

def Frame.route (f : Frame) (key : Nat) : Place :=
  if key < f.start then .low
  else if key < f.start + f.width then .cell (Ring.pos f.width f.head (key - f.start))
  else .high

def Frame.shift (f : Frame) (right : Bool) (d : Nat) : Frame :=
  ⟨if right then f.start + d else f.start - d, f.width, Dense.turn right f.width f.head d⟩

def Frame.fits (f : Frame) (maxKey : Nat) :=
  f.head < f.width ∧ f.width ≤ sentinel ∧ f.start + (f.width - 1) ≤ maxKey

/-- A price behind the moving window has no event and so cannot
shorten the proposed travel. -/
def event (f : Frame) (right : Bool) (limit key : Nat) : Nat :=
  if right then
    if key < f.start then limit
    else if key < f.start + f.width then key - f.start + 1
    else key - (f.start + (f.width - 1))
  else
    if key ≥ f.start + f.width then limit
    else if key ≥ f.start then f.start + (f.width - 1) - key + 1
    else f.start - key

def travel (f : Frame) (right : Bool) (limit : Nat) (keys : List Nat) :=
  keys.foldr (fun k rest => min (event f right limit k) rest) limit

variable {f : Frame} {right : Bool} {limit key d t maxKey : Nat} {keys : List Nat}

theorem travel_spec (cut : f.head < f.width) (moving : 0 < limit) (right : Bool)
    (keys : List Nat) :
    let dist := travel f right limit keys
    0 < dist ∧ dist ≤ limit ∧ (∀ k ∈ keys, dist ≤ event f right limit k) ∧
      (dist = limit ∨ ∃ k ∈ keys, dist = event f right limit k) := by
  induction keys with
  | nil => exact ⟨moving, Nat.le_refl _, by simp, Or.inl rfl⟩
  | cons k ks ih =>
    obtain ⟨pos, le, least, hit⟩ := ih
    have one : 0 < event f right limit k := by
      unfold event
      split <;> repeat' split
      all_goals omega
    change 0 < min (event f right limit k) (travel f right limit ks) ∧ _
    let old := travel f right limit ks
    have eq : travel f right limit (k::ks) = min (event f right limit k) old := rfl
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [eq]; omega
    · intro i hi
      rw [eq]
      rcases List.mem_cons.mp hi with rfl | mem
      · exact Nat.min_le_left ..
      exact Nat.le_trans (Nat.min_le_right ..) (least i mem)
    · rw [eq]
      by_cases lt : event f right limit k ≤ old
      · exact .inr ⟨k, List.mem_cons_self, Nat.min_eq_left lt⟩
      rw [Nat.min_eq_right (by omega)]
      rcases hit with same | ⟨i, mem, same⟩
      · exact .inl same
      exact .inr ⟨i, List.mem_cons_of_mem _ mem, same⟩

/-- Endpoints suffice. For right travel this requires only the minimum
dense and high keys. For left travel it requires the two maxima. -/
def covers (f : Frame) (right : Bool) (ends keys : List Nat) :=
  ends ⊆ keys ∧ ∀ k ∈ keys, (if right then f.start ≤ k else k < f.start + f.width) →
    ∃ e ∈ ends, (f.start ≤ k ↔ f.start ≤ e) ∧
      (k < f.start + f.width ↔ e < f.start + f.width) ∧ (if right then e ≤ k else k ≤ e)

theorem endpoints {ends : List Nat} (cut : f.head < f.width) (moving : 0 < limit)
    (extrema : covers f right ends keys) :
    travel f right limit ends = travel f right limit keys := by
  obtain ⟨_, cap, bound, he⟩ := travel_spec cut moving right ends
  obtain ⟨_, stop, all, hk⟩ := travel_spec cut moving right keys
  apply Nat.le_antisymm
  · rcases hk with stop | ⟨k, mem, hit⟩
    · exact stop.symm ▸ cap
    rw [hit]
    by_cases live : if right then f.start ≤ k else k < f.start + f.width
    · obtain ⟨e, here, a, b, c⟩ := extrema.2 k mem live
      apply Nat.le_trans (bound e here)
      cases right <;> simp only [event, if_true, Bool.false_eq_true, if_false] at * <;>
        repeat' split
      all_goals omega
    cases right <;> simp only [event, if_true, Bool.false_eq_true, if_false] at live ⊢ <;>
      split <;> omega
  · rcases he with same | ⟨k, mem, hit⟩
    · exact same.symm ▸ stop
    rw [hit]
    exact all k (extrema.1 mem)

def step (f : Frame) (target : Nat) (keys : List Nat) : Frame :=
  if f.width = 0 ∨ target = f.start then f
  else if f.start < target then f.shift true (travel f true (target - f.start) keys)
  else f.shift false (travel f false (f.start - target) keys)

theorem progress (cut : f.head < f.width) (goal : t ≠ f.start) (keys : List Nat) :
    let next := step f t keys
    next.head < next.width ∧ next.width = f.width ∧
      ((f.start < next.start ∧ next.start ≤ t) ∨ (t ≤ next.start ∧ next.start < f.start)) := by
  unfold step
  rw [if_neg (by omega)]
  split
  · have ⟨pos, le, more⟩ := travel_spec cut (show 0 < t - f.start by omega) true keys
    clear more
    exact ⟨Dense.turn_lt cut .., rfl, .inl ⟨by simp [Frame.shift]; omega, by simp [Frame.shift]; omega⟩⟩
  · have ⟨pos, le, more⟩ := travel_spec cut (show 0 < f.start - t by omega) false keys
    clear more
    exact ⟨Dense.turn_lt cut .., rfl, .inr ⟨by simp [Frame.shift]; omega, by simp [Frame.shift]; omega⟩⟩

theorem step_fits (ok : f.fits maxKey) (target : t + (f.width - 1) ≤ maxKey) (keys : List Nat) :
    (step f t keys).fits maxKey := by
  by_cases same : t = f.start
  · simpa [step, same] using ok
  obtain ⟨cut, width, between⟩ := progress ok.1 same keys
  obtain ⟨_, fit, last⟩ := ok
  exact ⟨cut, by omega, by omega⟩


/-- A location is indexed by the logical price. Only the outgoing key
and the incoming key are edited, even when the spans are disjoint. -/
abbrev Locations := Nat → Place

def transfer (right : Bool) (next : Frame) (old : Locations) (k : Nat) :=
  if right then
    if k + 1 = next.start then Place.low
    else if k + 1 = next.start + next.width then
      Place.cell (Ring.pos next.width next.head (next.width - 1))
    else old k
  else
    if k = next.start + next.width then Place.high
    else if k = next.start then Place.cell next.head
    else old k

def relocate (f next : Frame) (old : Locations) : Locations :=
  if f.start = next.start then old else transfer (decide (f.start < next.start)) next old

def Aligned (f : Frame) (old : Locations) (keys : List Nat) :=
  ∀ k ∈ keys, old k = f.route k

variable {old : Locations}

theorem transfer_right (cut : f.head < f.width) (pos : 0 < d)
    (bound : d ≤ event f true limit key) (atKey : old key = f.route key) :
    transfer true (f.shift true d) old key = (f.shift true d).route key := by
  simp only [transfer, Frame.shift, if_true, atKey, Frame.route]
  simp only [event, if_true] at bound
  by_cases low : key < f.start
  · rw [if_neg (by omega), if_neg (by omega), if_pos low, if_pos (by omega)]
  rw [if_neg low] at bound ⊢
  by_cases dense : key < f.start + f.width
  · rw [if_pos dense] at bound ⊢
    by_cases exit : key + 1 = f.start + d
    · rw [if_pos exit, if_pos (by omega)]
    rw [if_neg exit, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    exact congrArg Place.cell (Dense.overlap_right cut dense (by omega)).symm
  rw [if_neg dense] at bound ⊢
  rw [if_neg (by omega), if_neg (show ¬key < f.start + d by omega)]
  split
  · rw [if_pos (by omega), show key - (f.start + d) = f.width - 1 by omega]
  · rw [if_neg (by omega)]

theorem transfer_left (cut : f.head < f.width) (pos : 0 < d) (safe : d ≤ f.start)
    (bound : d ≤ event f false limit key) (atKey : old key = f.route key) :
    transfer false (f.shift false d) old key = (f.shift false d).route key := by
  simp only [transfer, Frame.shift, Bool.false_eq_true, if_false, atKey, Frame.route]
  simp only [event, Bool.false_eq_true, if_false] at bound
  by_cases high : key ≥ f.start + f.width
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega)]
  rw [if_neg high] at bound
  by_cases dense : key ≥ f.start
  · rw [if_pos dense] at bound
    by_cases exit : key = f.start - d + f.width
    · rw [if_pos exit, if_neg (by omega), if_neg (by omega)]
    rw [if_neg exit, if_neg (by omega), if_neg (by omega), if_pos (by omega),
        if_neg (by omega), if_pos (by omega)]
    exact congrArg Place.cell (Dense.overlap_left cut dense (by omega) safe).symm
  rw [if_neg dense] at bound
  rw [if_neg (by omega), if_pos (show key < f.start by omega)]
  split
  · rw [if_neg (by omega), if_pos (by omega), show key - (f.start - d) = 0 by omega]
    have lt := Dense.turn_lt cut false d
    simp [Ring.pos, lt]
  · rw [if_pos (by omega)]

theorem relocate_ok (cut : f.head < f.width) (ok : Aligned f old keys) (goal : Nat) :
    let next := step f goal keys
    Aligned next (relocate f next old) keys := by
  by_cases stop : goal = f.start
  · simpa [step, stop, relocate] using ok
  intro next k live
  unfold next step
  rw [if_neg (by omega)]
  split
  · have ⟨pos, _, bound, _⟩ := travel_spec cut (show 0 < goal - f.start by omega) true keys
    have move : f.start < (f.shift true (travel f true (goal-f.start) keys)).start :=
      Nat.lt_add_of_pos_right pos
    rw [relocate, if_neg (Nat.ne_of_lt move), decide_eq_true move]
    exact transfer_right cut pos (bound k live) (ok k live)
  · obtain ⟨pos, le, bound, more⟩ := travel_spec cut (show 0 < f.start - goal by omega) false keys
    clear more
    have move : (f.shift false (travel f false (f.start-goal) keys)).start < f.start := by
      simp [Frame.shift]; omega
    rw [relocate, if_neg (Nat.ne_of_gt move), decide_eq_false (by omega)]
    exact transfer_left cut pos (by omega) (bound k live) (ok k live)

theorem unchanged (f next : Frame) (old : Locations) (k : Nat)
    (outgoing : k + 1 ≠ next.start ∧ k ≠ next.start + next.width)
    (incoming : k + 1 ≠ next.start + next.width ∧ k ≠ next.start) :
    relocate f next old k = old k := by
  rw [relocate]
  split
  · rfl
  simp [transfer, outgoing.1, outgoing.2, incoming.1, incoming.2]


def covered (f : Frame) (k : Nat) : Bool := f.start ≤ k && k < f.start + f.width

def crossings (incoming : Bool) (f next : Frame) (keys : List Nat) :=
  keys.filter fun k => (covered f k != incoming) && (covered next k == incoming)

/-- Across the two sides together there is at most one key per edited
edge. This includes a simultaneous eviction and admission. -/
theorem one_each (cut : f.head < f.width) (unique : keys.Nodup) (goal : Nat)
    (incoming : Bool) : (crossings incoming f (step f goal keys) keys).length ≤ 1 := by
  let after := step f goal keys
  let edge := if f.start < goal then
      (if incoming then after.start + after.width - 1 else after.start - 1)
    else (if incoming then after.start else after.start + after.width)
  apply subset_length (ys := [edge]) (unique.sublist List.filter_sublist)
  intro k live
  have ⟨mem, hit⟩ := List.mem_filter.mp live
  simp only [List.mem_singleton]
  unfold edge after
  by_cases stop : goal = f.start
  · cases incoming <;> simp [step, stop] at hit
  by_cases rightward : f.start < goal
  · have cap := (travel_spec cut (show 0 < goal - f.start by omega) true keys).2.2.1 k mem
    simp only [step, if_neg (show ¬(f.width = 0 ∨ goal = f.start) by omega), if_pos rightward,
      Frame.shift, event, if_true, covered] at hit cap ⊢
    cases incoming <;> simp at hit ⊢ <;> split at cap <;> try split at cap
    all_goals omega
  · have cap := (travel_spec cut (show 0 < f.start - goal by omega) false keys).2.2.1 k mem
    simp only [step, if_neg (show ¬(f.width = 0 ∨ goal = f.start) by omega), if_neg rightward,
      Frame.shift, event, Bool.false_eq_true, if_false, covered] at hit cap ⊢
    cases incoming <;> simp at hit ⊢ <;> split at cap <;> try split at cap
    all_goals omega

/-- Remaining possible edge crossings of a stationary set of keys. -/
def weight (right : Bool) (f : Frame) (k : Nat) :=
  if k < f.start then (if right then 0 else 2)
  else if k < f.start + f.width then 1 else (if right then 2 else 0)

def potential (right : Bool) (f : Frame) (keys : List Nat) :=
  (keys.map (weight right f)).sum

theorem potential_bound (right : Bool) (f : Frame) (keys : List Nat) :
    potential right f keys ≤ 2 * keys.length := by
  induction keys with
  | nil => simp [potential]
  | cons k ks ih =>
    change weight right f k + potential right f ks ≤ _
    rw [List.length_cons]
    unfold weight
    split <;> repeat' split
    all_goals omega

private theorem falls {g : Frame}
    (weak : ∀ k ∈ keys, weight right g k ≤ weight right f k)
    (strict : ∃ k ∈ keys, weight right g k < weight right f k) :
    potential right g keys < potential right f keys := by
  induction keys with
  | nil => simp at strict
  | cons a ks ih =>
    have one := weak a List.mem_cons_self
    have rest := fun k (hk : k ∈ ks) => weak k (List.mem_cons_of_mem _ hk)
    change weight right g a + potential right g ks < weight right f a + potential right f ks
    obtain ⟨k, mem, lt⟩ := strict
    rcases List.mem_cons.mp mem with rfl | other
    · have le : potential right g ks ≤ potential right f ks := by
        clear ih weak mem
        induction ks with
        | nil => exact Nat.le_refl _
        | cons b bs tail =>
          exact Nat.add_le_add (rest _ List.mem_cons_self)
            (tail (fun j hj => rest j (List.mem_cons_of_mem _ hj)))
      omega
    have decrease := ih rest ⟨k, other, lt⟩
    omega

theorem decrease (cut : f.head < f.width) (moving : 0 < limit)
    (safe : right = false → limit ≤ f.start)
    (short : travel f right limit keys < limit) :
    potential right (f.shift right (travel f right limit keys)) keys < potential right f keys := by
  obtain ⟨pos, _, _, witness⟩ := travel_spec cut moving right keys
  apply falls
  · intro k _
    cases right <;> simp only [Frame.shift, weight, if_true, Bool.false_eq_true, if_false] <;>
      repeat' split
    all_goals omega
  obtain ⟨k, mem, hit⟩ := witness.resolve_left (Nat.ne_of_lt short)
  refine ⟨k, mem, ?_⟩
  cases right <;> simp only [Frame.shift, weight, event, if_true, Bool.false_eq_true,
    if_false, forall_const, implies_true, true_implies] at hit safe ⊢ <;> repeat' split at hit
  all_goals repeat' split
  all_goals omega

def runSteps (target : Nat) (keys : List Nat) : Nat → Frame → Frame
  | 0, x => x
  | n+1, x => runSteps target keys n (step x target keys)

private theorem arrived (stop : f.start = t) (n : Nat) :
    (runSteps t keys n f).start = t := by
  induction n with
  | zero => exact stop
  | succ n ih => simpa [runSteps, step, stop] using ih

private theorem finish {n : Nat} (cut : f.head < f.width)
    (budget : potential (decide (f.start < t)) f keys < n) :
    (runSteps t keys n f).start = t := by
  induction n generalizing f with
  | zero => omega
  | succ n ih =>
    rw [runSteps]
    by_cases done : (step f t keys).start = t
    · exact arrived done n
    have ne : t ≠ f.start := by
      intro eq
      simp [step, eq] at done
    obtain ⟨next, _, between⟩ := progress cut ne keys
    apply ih next
    by_cases rightward : f.start < t
    · have lt : (step f t keys).start < t := by omega
      rw [decide_eq_true rightward] at budget
      rw [decide_eq_true lt]
      simp only [step, if_neg (show ¬(f.width = 0 ∨ t = f.start) by omega), if_pos rightward] at lt ⊢
      have drop := decrease (keys := keys) (right := true) cut
        (show 0 < t-f.start by omega) (by simp) (by simp [Frame.shift] at lt; omega)
      omega
    · have lt : ¬(step f t keys).start < t := by omega
      rw [decide_eq_false rightward] at budget
      rw [decide_eq_false lt]
      simp only [step, if_neg (show ¬(f.width = 0 ∨ t = f.start) by omega), if_neg rightward] at done ⊢
      have drop := decrease (keys := keys) (right := false) cut
        (show 0 < f.start-t by omega) (by simp) (by
          simp [Frame.shift] at done
          have := (travel_spec cut (show 0 < f.start-t by omega) false keys).2.1
          omega)
      omega

theorem catch_up (cut : f.head < f.width) (target : Nat) (keys : List Nat) :
    (runSteps target keys (2 * keys.length + 1) f).start = target :=
  finish cut (Nat.lt_succ_of_le (potential_bound ..))

end Mazesoba.Storage.Sliding
