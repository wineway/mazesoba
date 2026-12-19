import Mazesoba.Storage.Execute

/-! An ordered prefix makes the previous entry and the cached bid
sufficient for snapshot validation. Invalid ordering precedes crossing. -/

namespace Mazesoba.Storage

variable {cfg : Config} {s : Book} {d : Side} {o : Order}

def follows (prev : Option Entry) (d : Side) (o : Order) : Bool :=
  match prev with
  | none => true
  | some x =>
    if x.side = d.byte then before d x.order.price o.price
    else x.side == Side.buy.byte

private theorem last_all {xs : List Order} (sorted : Sorted d xs) (o : Order) :
    xs.all (fun x => before d x.price o.price) =
      match xs.getLast? with
      | none => true
      | some x => before d x.price o.price := by
  cases h : xs.getLast? with
  | none => rw [List.getLast?_eq_none_iff.mp h]; rfl
  | some x =>
    obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp h
    apply Bool.eq_iff_iff.mpr
    rw [List.all_eq_true]
    refine ⟨fun f => f x (by simp), ?_⟩
    intro ok y hy
    rcases List.mem_append.mp hy with mem | same
    · exact before_trans ((List.pairwise_append.mp sorted).2.2 _ mem x (by simp)) ok
    · simp at same
      rwa [same]

theorem previous_ok (h : WF cfg s) (d : Side) (o : Order) :
    follows s.entries.getLast? d o = inSequence s d o := by
  have all := last_all (h.sides d).ownSorted o
  rw [inSequence, all, Book.entries, List.getLast?_append,
    List.getLast?_map, List.getLast?_map]
  cases asks : s.asks.getLast? with
  | none =>
    have empty := List.getLast?_eq_none_iff.mp asks
    cases d <;> cases bids : s.bids.getLast? <;>
      simp [Book.side, empty, bids, follows, Side.byte, Option.or]
  | some x =>
    have nonempty : s.asks.isEmpty = false :=
      Bool.eq_false_iff.mpr fun bad => by rw [List.isEmpty_iff.mp bad] at asks; contradiction
    cases d <;> simp [Book.side, nonempty, asks, follows, Side.byte, Option.or]

def spreadCheck (bid : Option Price) (d : Side) (o : Order) : Bool :=
  match d, bid with
  | .sell, some price => !before .sell o.price price
  | _, _ => true

theorem spread_ok (h : WF cfg s) (ordered : inSequence s d o = true) :
    spreadCheck (s.best .buy) d o = uncrossed s d o := by
  cases d with
  | buy =>
    have empty : s.asks = [] := by simp [inSequence] at ordered; exact ordered.1
    simp [spreadCheck, uncrossed, Side.flip, Book.side, empty]
  | sell =>
    cases bids : s.bids with
    | nil => simp [spreadCheck, uncrossed, Book.best, Side.flip, Book.side, bids]
    | cons x xs =>
      have ord := h.ownSorted
      rw [bids] at ord
      simp only [spreadCheck, uncrossed, Book.best, Side.flip, Book.side, bids,
        List.head?_cons, Option.map]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_eq_true', List.all_eq_true]
      refine ⟨?_, fun f => f x (by simp)⟩
      intro ok y mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact ok
      have le := (List.pairwise_cons.mp ord).1 y later
      simp [before] at ok le ⊢
      omega

theorem snoc_ordered (ordered : inSequence s d o = true) :
    orient d (enqueue d o (s.side d)) (s.side d.flip) = snoc s d o := by
  have all := (Bool.and_eq_true_iff.mp ordered).2
  have eq : ∀ xs : List Order, xs.all (fun x => before d x.price o.price) = true →
      enqueue d o xs = xs ++ [o] := by
    intro xs
    induction xs with
    | nil => intro; rfl
    | cons a as' ih =>
      simp only [List.all_cons, Bool.and_eq_true]
      rintro ⟨ok, tail⟩
      rw [enqueue, if_pos ok, ih tail, List.cons_append]
  rw [eq _ all]
  cases d <;> rfl

end Mazesoba.Storage
