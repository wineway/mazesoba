import Mazesoba.Step

namespace Mazesoba

variable {cfg : Config} {d : Side} {xs ys : List Order}

@[simp] theorem volume_nil : volume [] = 0 := rfl

@[simp] theorem volume_cons (x : Order) (xs : List Order) :
    volume (x :: xs) = x.qty.val + volume xs := by simp [volume]

@[simp] theorem volume_append (xs ys : List Order) :
    volume (xs ++ ys) = volume xs + volume ys := by
  induction xs <;> simp_all [Nat.add_assoc]

@[simp] theorem volume_orient (d : Side) (xs ys : List Order) :
    (orient d xs ys).volume = volume xs + volume ys := by
  cases d <;> simp [Book.volume, Book.orders, orient, Nat.add_comm]

/-- A resting queue position depends only on price and arrival order. -/
theorem enqueue_fifo (d : Side) (o : Order) (xs : List Order) :
    let prior := fun x : Order => before d x.price o.price
    enqueue d o xs = xs.takeWhile prior ++ o :: xs.dropWhile prior := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : before d x.price o.price <;>
      simp [enqueue, List.takeWhile_cons, List.dropWhile_cons, h, ih]

theorem enqueue_perm (d : Side) (o : Order) (xs : List Order) :
    (o :: xs).Perm (enqueue d o xs) := by
  rw [enqueue_fifo]
  exact List.perm_cons_append_cons o (by rw [List.takeWhile_append_dropWhile])

@[simp] theorem length_enqueue (d : Side) (o : Order) (xs : List Order) :
    (enqueue d o xs).length = xs.length + 1 := (enqueue_perm d o xs).length_eq.symm

@[simp] theorem volume_enqueue (d : Side) (o : Order) (xs : List Order) :
    volume (enqueue d o xs) = o.qty.val + volume xs := by
  induction xs with
  | nil => simp [enqueue]
  | cons x xs ih =>
    rw [enqueue]
    split <;> simp [ih] <;> omega

theorem sorted_enqueue (h : Sorted d xs) (o : Order) : Sorted d (enqueue d o xs) := by
  induction xs with
  | nil => simp [enqueue, Sorted]
  | cons x xs ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp h
    rw [enqueue]
    split
    next hx =>
      refine List.pairwise_cons.mpr ⟨?_, ih tail⟩
      intro y hy
      rcases List.mem_cons.mp ((enqueue_perm d o xs).mem_iff.mpr hy) with rfl | hmem
      · exact hx
      · exact first _ hmem
    next hx =>
      have earlier := before_of_not (Bool.eq_false_iff.mpr hx)
      refine List.pairwise_cons.mpr ⟨?_, h⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hmem
      · exact earlier
      · exact before_trans earlier (first _ hmem)

/-- Combining a fresh slot with a possibly shortened opposing side. -/
theorem good_enqueue {o : Order} (h : Good cfg d xs ys) (valid : o.Valid cfg)
    (fresh : o.id ∉ (xs ++ ys).map Order.id)
    (room : xs.length + 1 + ys.length ≤ cfg.capacity)
    (clear : ∀ y ∈ ys, before d o.price y.price = false) :
    Good cfg d (enqueue d o xs) ys := by
  have perm := enqueue_perm d o xs
  refine ⟨?_, h.oppValid, sorted_enqueue h.ownSorted o, h.oppSorted, ?_, ?_, ?_⟩
  · intro a ha
    rcases List.mem_cons.mp (perm.mem_iff.mpr ha) with rfl | hmem
    · exact valid
    · exact h.ownValid _ hmem
  · apply ((perm.append_right ys).map Order.id).nodup
    exact List.nodup_cons.mpr ⟨fresh, h.unique⟩
  · simpa using room
  · intro a ha
    rcases List.mem_cons.mp (perm.mem_iff.mpr ha) with rfl | hmem
    · exact clear
    · exact h.spread _ hmem

theorem erase_wf {s : Book} (h : WF cfg s) (id : Nat) : WF cfg (s.erase id) := by
  have b : (eraseId id s.bids).Sublist s.bids := List.filter_sublist
  have a : (eraseId id s.asks).Sublist s.asks := List.filter_sublist
  exact ⟨fun x hx => h.ownValid x (b.subset hx), fun x hx => h.oppValid x (a.subset hx),
    List.Pairwise.sublist b h.ownSorted, List.Pairwise.sublist a h.oppSorted,
    ((b.append a).map Order.id).nodup h.unique,
    Nat.le_trans (Nat.add_le_add b.length_le a.length_le) h.capacity,
    fun x hx y hy => h.spread x (b.subset hx) y (a.subset hy)⟩

end Mazesoba
