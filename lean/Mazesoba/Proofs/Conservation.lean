import Mazesoba.Proofs.Step

namespace Mazesoba

/-- Quantities are local to this command. The same numeric ID can refer to
a new order in a later command. Absent orders have zero resting quantity. -/
def resting (id : Nat) : List Order → Nat
  | [] => 0
  | o :: os => (if o.id = id then o.qty.val else 0) + resting id os

def taken (id : Nat) : List Trade → Nat
  | [] => 0
  | f :: fs => (if f.maker = id then f.amount.val else 0) + taken id fs

theorem resting_zero (id : Nat) (xs : List Order) (miss : id ∉ xs.map Order.id) :
    resting id xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at miss
    simp [resting, Ne.symm miss.1, ih miss.2]

theorem resting_unique (o : Order) (xs : List Order) (mem : o ∈ xs)
    (unique : (xs.map Order.id).Nodup) : resting o.id xs = o.qty.val := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with rfl | hx
    · simp [resting, resting_zero _ _ fresh]
    · have diff : x.id ≠ o.id := fun eq =>
        fresh (eq.symm ▸ List.mem_map_of_mem hx)
      simp [resting, diff, ih hx tail]

@[simp] theorem resting_append (id : Nat) (xs ys : List Order) :
    resting id (xs ++ ys) = resting id xs + resting id ys := by
  induction xs <;> simp_all [resting, Nat.add_assoc]

@[simp] theorem resting_orient (id : Nat) (d : Side) (xs ys : List Order) :
    resting id (orient d xs ys).orders = resting id xs + resting id ys := by
  cases d <;> simp [Book.orders, orient, Nat.add_comm]

theorem resting_enqueue (id : Nat) (d : Side) (t : Order) (diff : t.id ≠ id) (xs : List Order) :
    resting id (enqueue d t xs) = resting id xs := by
  induction xs with
  | nil => simp [resting, enqueue, diff]
  | cons x xs ih =>
    rw [enqueue]
    split <;> simp [resting, ih, diff]

theorem sweep_per_maker (id : Nat) (d : Side) (t : Order) (r : Nat) (xs : List Order) :
    let w := sweep d t r xs
    resting id xs = resting id w.makers + taken id w.trades := by
  induction xs generalizing r with
  | nil => rfl
  | cons m ms ih =>
    simp only [sweep]
    split
    · simp [taken]
    · split
      · have rec := ih (r - m.qty.val)
        simp only [resting, taken, fill]
        omega
      · simp only [resting, taken, fill]
        split <;> omega

theorem erase_volume (id : Nat) (xs : List Order) :
    volume xs = volume (eraseId id xs) + resting id xs := by
  unfold eraseId
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases eq : x.id = id <;> simp [resting, eq] <;> omega

variable {cfg : Config} {s : Book}

theorem cancel_exact (h : WF cfg s) (o : Order) (mem : o ∈ s.orders) :
    let out := step cfg s (.cancel o.id)
    out = silent (s.erase o.id) .cancelled ∧
    out.book.orders = s.orders.filter (fun x => x.id != o.id) ∧
    o.id ∉ out.book.ids ∧ s.volume = out.book.volume + o.qty.val := by
  have id : o.id ∈ s.ids := List.mem_map_of_mem mem
  have removed : (s.erase o.id).orders = eraseId o.id s.orders := by
    simp [Book.erase, Book.orders, eraseId, List.filter_append]
  have none : o.id ∉ (s.erase o.id).ids := by
    rw [Book.ids, removed]
    simp [eraseId]
  have vol := erase_volume o.id s.orders
  rw [resting_unique o _ mem h.unique, ← removed] at vol
  simp only [step, cancel, if_pos id]
  exact ⟨trivial, removed, none, vol⟩

theorem cancel_unknown (cfg : Config) {id : Nat} (absent : id ∉ s.ids) :
    step cfg s (.cancel id) = silent s .unknown_id := by
  simp [step, cancel, absent]

/-- Even a previously full book can accept a valid new order with the
cancelled ID at the very next command, at any price and on either side. -/
theorem cancel_reuse (h : WF cfg s) {o t : Order} (mem : o ∈ s.orders)
    (valid : t.Valid cfg) (same : t.id = o.id) (d : Side) :
    let b := (step cfg s (.cancel o.id)).book
    (step cfg b (.limit ⟨d.byte, t⟩)).result.code = .accepted := by
  obtain ⟨cancelled, removed, absent, _⟩ := cancel_exact h o mem
  let b := (step cfg s (.cancel o.id)).book
  have wf : WF cfg b := by simpa [b, cancelled, silent] using erase_wf h o.id
  have shorter : b.orders.length < s.orders.length := by
    rw [show b.orders = _ from removed]
    exact List.length_filter_lt_length_iff_exists.mpr ⟨o, mem, by simp⟩
  have room : b.size < cfg.capacity := by
    have cap : s.size ≤ cfg.capacity := h.capacity
    simpa [Book.size, Book.orders] using Nat.lt_of_lt_of_le shorter
      (show s.orders.length ≤ cfg.capacity by simpa [Book.size, Book.orders] using cap)
  have ok : ¬ atCapacity cfg b d t := fun full => Nat.ne_of_lt room full.1
  have fits := Nat.not_lt.mp (mt (proposal_overflow wf d valid.2.2).mp ok)
  have fresh : t.id ∉ b.ids := same.symm ▸ absent
  change (step cfg b (.limit ⟨d.byte, t⟩)).result.code = .accepted
  simp [step, Nat.ne_of_gt valid.2.1, Nat.ne_of_gt valid.2.2, fresh, execute,
    Nat.not_lt_of_ge fits]

theorem accepted_form {e : Entry}
    (accepted : (step cfg s (.limit e)).result.code = .accepted) :
    ∃ d, direction e.side = some d ∧ e.order.id ∉ s.ids ∧
      let w := sweep d e.order e.order.qty.val (s.side d.flip)
      step cfg s (.limit e) =
        ⟨proposal d e.order (s.side d) w,
          ⟨.accepted, ⟨e.order.qty.val - w.remaining⟩, ⟨w.remaining⟩⟩, w.trades⟩ := by
  simp only [step, execute] at accepted ⊢
  split at accepted
  · contradiction
  next d dir =>
    refine ⟨d, dir, ?_⟩
    split at accepted
    · contradiction
    next hp =>
      split at accepted
      · contradiction
      next hq =>
        split at accepted
        · contradiction
        next fresh =>
          split at accepted
          · contradiction
          next room => simp [hp, hq, fresh, room]

structure Conserves (s : Book) (t : Order) (out : Outcome) : Prop where
  reported : out.result.filled.val = filled out.trades
  input : t.qty.val = out.result.remaining.val + filled out.trades
  total : s.volume + t.qty.val = out.book.volume + 2 * filled out.trades
  maker : ∀ o ∈ s.orders, o.qty.val = resting o.id out.book.orders + taken o.id out.trades
  live : t.id ∈ out.book.ids ↔ 0 < out.result.remaining.val

private theorem proposal_volume (s : Book) (d : Side) (t : Order) (w : Sweep) :
    (proposal d t (s.side d) w).volume =
      volume (s.side d) + w.remaining + volume w.makers := by
  unfold proposal
  rw [volume_orient]
  split <;> simp_all [Nat.add_comm]

private theorem proposal_maker (s : Book) (d : Side) (t : Order) (id : Nat)
    (diff : t.id ≠ id) :
    let w := sweep d t t.qty.val (s.side d.flip)
    resting id s.orders =
      resting id (proposal d t (s.side d) w).orders + taken id w.trades := by
  have old : resting id s.orders = resting id (s.side d) + resting id (s.side d.flip) := by
    rw [← resting_orient id d, orient_side]
  rw [old, sweep_per_maker id d t t.qty.val (s.side d.flip)]
  simp only [proposal, resting_orient, Nat.add_assoc]
  split
  · rfl
  · rw [resting_enqueue id d { t with qty := ⟨(sweep d t t.qty.val (s.side d.flip)).remaining⟩ }
      diff]

private theorem proposal_live (s : Book) (d : Side) (t : Order) (fresh : t.id ∉ s.ids) :
    let w := sweep d t t.qty.val (s.side d.flip)
    t.id ∈ (proposal d t (s.side d) w).ids ↔ 0 < w.remaining := by
  have no : t.id ∉ ((s.side d ++ s.side d.flip).map Order.id) :=
    fun h => fresh ((ids_sides s d t.id).mp h)
  have sub := (sweep_remainder d t t.qty.val (s.side d.flip)).ids
  simp only [List.map_append, List.mem_append, not_or] at no
  let w := sweep d t t.qty.val (s.side d.flip)
  have miss : t.id ∉ w.makers.map Order.id := fun h => no.2 (sub.subset h)
  have ids (xs ys : List Order) : t.id ∈ (orient d xs ys).ids ↔
      t.id ∈ xs.map Order.id ∨ t.id ∈ ys.map Order.id := by
    cases d <;> simp [orient, Book.ids, Book.orders, or_comm]
  change t.id ∈ (proposal d t (s.side d) w).ids ↔ 0 < w.remaining
  rw [proposal, ids]
  split
  next zero => simp [no.1, miss, zero]
  next live =>
    have p := (enqueue_perm d { t with qty := ⟨w.remaining⟩ } (s.side d)).map Order.id
    rw [← p.mem_iff]
    simp [Nat.pos_of_ne_zero live]

theorem accepted_conserves (h : WF cfg s) {e : Entry}
    (accepted : (step cfg s (.limit e)).result.code = .accepted) :
    Conserves s e.order (step cfg s (.limit e)) := by
  obtain ⟨d, _, fresh, form⟩ := accepted_form accepted
  rw [form]
  have bal := sweep_balance d e.order e.order.qty.val (s.side d.flip)
  have ht := bal.taker
  have hm := bal.makers
  constructor
  · dsimp only
    omega
  · exact ht
  · dsimp only
    rw [proposal_volume, ← volume_sides s d]
    omega
  · intro o mem
    have diff : e.order.id ≠ o.id :=
      fun eq => fresh (eq.symm ▸ List.mem_map_of_mem mem)
    rw [← resting_unique o _ mem h.unique]
    exact proposal_maker s d e.order o.id diff
  · exact proposal_live s d e.order fresh

/-- At the command boundary, each positive fill comes from the oldest
remaining maker at the best eligible price. -/
theorem accepted_priority (h : WF cfg s) {e : Entry}
    (accepted : (step cfg s (.limit e)).result.code = .accepted) :
    let ts := (step cfg s (.limit e)).trades
    ∃ d, direction e.side = some d ∧
      (ts.map (fun f => (f.maker, f.price))).IsPrefix
        ((s.side d.flip).map (fun x => (x.id, x.price))) ∧
      (ts.map Trade.maker).Nodup ∧
      ts.Pairwise (fun a b => before d.flip a.price b.price = true) ∧
      (∀ f ∈ ts, f.taker = e.order.id ∧ 0 < f.amount.val ∧
        before d e.order.price f.price = true) ∧
      ts.length ≤ cfg.capacity := by
  obtain ⟨d, dir, _, form⟩ := accepted_form accepted
  have sides := h.sides d
  have uniq := sides.unique
  rw [List.map_append, List.Nodup] at uniq
  have pair := price_time_priority d e.order e.order.qty.val (s.side d.flip)
    sides.oppSorted (List.pairwise_append.mp uniq).2.1
  have count := (sweep_balance d e.order e.order.qty.val (s.side d.flip)).count
  have cap := sides.capacity
  rw [form]
  exact ⟨d, dir, maker_prefix .., pair.1, pair.2,
    fill_limits d e.order _ _ (fun x hx => (sides.oppValid _ hx).2.2),
    Nat.le_trans count (by omega)⟩

end Mazesoba
