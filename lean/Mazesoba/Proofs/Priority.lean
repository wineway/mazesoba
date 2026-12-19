import Mazesoba.Proofs.Sweep

namespace Mazesoba

/-- The maker IDs and execution prices together form a prefix of the
original price-time queue. A skipped order would violate this property. -/
theorem maker_prefix (d : Side) (t : Order) (r : Nat) (xs : List Order) :
    ((sweep d t r xs).trades.map (fun f => (f.maker, f.price))).IsPrefix
      (xs.map (fun x => (x.id, x.price))) := by
  induction xs generalizing r with
  | nil => exact ⟨[], rfl⟩
  | cons m ms ih =>
    rw [sweep]
    split
    · exact ⟨_, rfl⟩
    · split
      · exact (List.prefix_cons_inj (m.id, m.price)).mpr (ih _)
      · exact ⟨ms.map (fun x => (x.id, x.price)), rfl⟩

theorem fill_limits (d : Side) (t : Order) (r : Nat) (xs : List Order)
    (pos : ∀ m ∈ xs, 0 < m.qty.val) :
    ∀ f ∈ (sweep d t r xs).trades, f.taker = t.id ∧ 0 < f.amount.val ∧
      before d t.price f.price = true := by
  induction xs generalizing r with
  | nil => simp [sweep]
  | cons m ms ih =>
    rw [sweep]
    split
    · simp
    next h =>
      have cross : before d t.price m.price = true := by
        cases he : before d t.price m.price <;> simp [he] at h ⊢
      split
      · intro f hf
        rcases List.mem_cons.mp hf with rfl | hmem
        · exact ⟨rfl, pos m (by simp), cross⟩
        · exact ih _ (fun x hx => pos x (by simp [hx])) _ hmem
      · have hr : 0 < r := by omega
        simp [fill, hr, cross]

theorem price_time_priority (d : Side) (t : Order) (r : Nat) (xs : List Order)
    (sorted : Sorted d.flip xs) (unique : (xs.map Order.id).Nodup) :
    let trades := (sweep d t r xs).trades
    (trades.map Trade.maker).Nodup ∧
    trades.Pairwise (fun a b => before d.flip a.price b.price = true) := by
  have fifo := maker_prefix d t r xs
  have ids := (fifo.map Prod.fst).sublist
  have prices := (fifo.map Prod.snd).sublist
  simp only [List.map_map, Function.comp_def] at ids prices
  have ord : (xs.map Order.price).Pairwise (fun a b => before d.flip a b = true) :=
    List.pairwise_map.mpr sorted
  exact ⟨ids.nodup unique, List.pairwise_map.mp (ord.sublist prices)⟩

theorem no_fills_iff (d : Side) (t : Order) (r : Nat) (xs : List Order)
    (hr : 0 < r) (sorted : Sorted d.flip xs) :
    (sweep d t r xs).trades = [] ↔ ¬ ∃ m ∈ xs, before d t.price m.price = true := by
  cases xs with
  | nil => simp [sweep]
  | cons m ms =>
    cases he : before d t.price m.price with
    | true =>
      rw [sweep]
      simp [Nat.ne_of_gt hr, he]
      split <;> simp
    | false =>
      have miss := sweep_maximal d t r (m :: ms) sorted
      simp only [sweep, he, or_true, if_true] at miss ⊢
      exact ⟨fun _ ⟨y, hy, cross⟩ => (Bool.eq_false_iff.mp (miss hr y hy)) cross,
        fun _ => trivial⟩

end Mazesoba
