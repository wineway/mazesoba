import Mazesoba.Proofs.Priority

namespace Mazesoba

variable {cfg : Config} {s : Book} {d : Side} {t : Order}

@[simp] theorem size_sides (s : Book) (d : Side) :
    (s.side d).length + (s.side d.flip).length = s.size := by
  rw [← size_orient d, orient_side]

@[simp] theorem volume_sides (s : Book) (d : Side) :
    volume (s.side d) + volume (s.side d.flip) = s.volume := by
  rw [← volume_orient d, orient_side]

theorem ids_sides (s : Book) (d : Side) (id : Nat) :
    id ∈ ((s.side d ++ s.side d.flip).map Order.id) ↔ id ∈ s.ids := by
  cases d <;> simp [Book.ids, Book.orders, Book.side, Side.flip, or_comm]

private theorem unchanged_when_no_fill (d : Side) (t : Order) (r : Nat) (xs : List Order)
    (no : (sweep d t r xs).trades = []) : sweep d t r xs = ⟨xs, r, []⟩ := by
  cases xs with
  | nil => rfl
  | cons m ms =>
    rw [sweep] at no ⊢
    split
    · rfl
    · split <;> simp_all

/-- A fill commits the command. A remainder after any fill implies a freed slot. -/
theorem room_after_fill (h : WF cfg s) (d : Side) (t : Order) :
    let w := sweep d t t.qty.val (s.side d.flip)
    w.trades ≠ [] → (proposal d t (s.side d) w).size ≤ cfg.capacity := by
  dsimp only
  intro trades
  have bal := sweep_balance d t t.qty.val (s.side d.flip)
  have cap := (h.sides d).capacity
  have len := bal.length
  unfold proposal
  rw [size_orient]
  split
  · omega
  next live =>
    have shorter := bal.freed (by omega) trades
    rw [length_enqueue]
    omega

theorem proposal_overflow (h : WF cfg s) (d : Side) (positive : 0 < t.qty.val) :
    cfg.capacity < (proposal d t (s.side d) (sweep d t t.qty.val (s.side d.flip))).size ↔
    atCapacity cfg s d t := by
  have miss := no_fills_iff d t t.qty.val (s.side d.flip) positive (h.sides d).oppSorted
  have cap : s.size ≤ cfg.capacity := h.capacity
  unfold atCapacity eligible
  rw [← miss]
  by_cases no : (sweep d t t.qty.val (s.side d.flip)).trades = []
  · rw [unchanged_when_no_fill _ _ _ _ no]
    simp [proposal, Nat.ne_of_gt positive]
    have sz := size_sides s d
    omega
  · exact ⟨fun over => False.elim (Nat.not_lt_of_ge (room_after_fill h d t no) over),
      fun contra => False.elim (no contra.2)⟩

theorem capacity_iff (h : WF cfg s) (d : Side) (positive : 0 < t.qty.val) :
    (execute cfg s d t).result.code = .capacity_exceeded ↔ atCapacity cfg s d t := by
  rw [← proposal_overflow h d positive]
  simp only [execute]
  split <;> simp_all [silent]

theorem execute_wf (h : WF cfg s) (d : Side) (valid : t.Valid cfg) (fresh : t.id ∉ s.ids) :
    WF cfg (execute cfg s d t).book := by
  let w := sweep d t t.qty.val (s.side d.flip)
  have base := (h.sides d).remainder (sweep_remainder d t t.qty.val (s.side d.flip))
  have f : t.id ∉ (s.side d ++ w.makers).map Order.id := by
    intro hx
    apply fresh
    apply (ids_sides s d t.id).mp
    simp only [List.map_append] at hx ⊢
    exact ((sweep_remainder d t t.qty.val (s.side d.flip)).ids.append_left _).subset hx
  unfold execute
  dsimp only
  split
  · exact h
  next ok =>
    change WF cfg (proposal d t (s.side d) w)
    change ¬ cfg.capacity < (proposal d t (s.side d) w).size at ok
    unfold proposal at ok ⊢
    split
    · exact base.wf
    next live =>
      have hr : 0 < w.remaining := by omega
      have bound : w.remaining ≤ t.qty.val :=
        Nat.le.intro (sweep_balance d t t.qty.val (s.side d.flip)).taker.symm
      have rv : ({ t with qty := ⟨w.remaining⟩ } : Order).Valid cfg :=
        ⟨⟨valid.1.1, valid.1.2.1, Nat.lt_of_le_of_lt bound valid.1.2.2⟩, valid.2.1, hr⟩
      rw [if_neg live, size_orient, length_enqueue] at ok
      exact (good_enqueue base rv f (Nat.le_of_not_lt ok)
        (sweep_maximal d t t.qty.val _ (h.sides d).oppSorted hr)).wf

end Mazesoba
