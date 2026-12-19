import Mazesoba.Snapshot

/-! A declarative snapshot predicate over the submitted entries. There is
no dependence on the incremental validator or its error codes. -/

namespace Mazesoba

def entryBefore (a b : Entry) : Prop :=
  if a.side = 0 then
    if b.side = 0 then before .buy a.order.price b.order.price = true
    else before .buy a.order.price b.order.price = false
  else b.side = 1 ∧ before .sell a.order.price b.order.price = true

def entryValid (cfg : Config) (e : Entry) : Prop :=
  (e.side = 0 ∨ e.side = 1) ∧ e.order.Valid cfg

structure Layout (cfg : Config) (entries : List Entry) : Prop where
  valid : ∀ e ∈ entries, entryValid cfg e
  sorted : entries.Pairwise entryBefore
  unique : (entries.map (fun e => e.order.id)).Nodup

def ValidSnapshot (cfg : Config) (snap : Snapshot) : Prop :=
  snap.meta = header cfg snap.entries.length ∧ snap.entries.length ≤ cfg.capacity ∧
  Layout cfg snap.entries

@[simp] theorem length_entries (s : Book) : s.entries.length = s.size := by
  simp [Book.entries, Book.size]

@[simp] theorem entry_ids (s : Book) :
    s.entries.map (fun e => e.order.id) = s.ids := by
  simp [Book.entries, Book.ids, Book.orders, Function.comp_def]

private def project (d : Side) (es : List Entry) :=
  es.filterMap (fun e => if e.side = d.byte then some e.order else none)

private theorem project_side (d : Side) (s : Book) : project d s.entries = s.side d := by
  cases d <;> simp [project, Book.side, Book.entries, Side.byte, Function.comp_def]

theorem entries_injective {s b : Book} (eq : s.entries = b.entries) : s = b := by
  have bid := congrArg (project .buy) eq
  have ask := congrArg (project .sell) eq
  simp only [project_side, Book.side] at bid ask
  cases s; cases b
  simp_all

theorem wf_iff_layout (cfg : Config) (s : Book) :
    WF cfg s ↔ Layout cfg s.entries ∧ s.size ≤ cfg.capacity := by
  have valid : (∀ e ∈ s.entries, entryValid cfg e) ↔
      (∀ x ∈ s.bids, x.Valid cfg) ∧ (∀ x ∈ s.asks, x.Valid cfg) := by
    simp [Book.entries, entryValid, Side.byte, or_imp, forall_and]
  have sorted : s.entries.Pairwise entryBefore ↔
      Sorted .buy s.bids ∧ Sorted .sell s.asks ∧
        ∀ x ∈ s.bids, ∀ y ∈ s.asks, before .buy x.price y.price = false := by
    simp [Book.entries, List.pairwise_append, List.pairwise_map, Sorted, entryBefore, Side.byte]
  constructor
  · intro h
    exact ⟨⟨valid.mpr ⟨h.ownValid, h.oppValid⟩,
      sorted.mpr ⟨h.ownSorted, h.oppSorted, h.spread⟩, by rw [entry_ids]; exact h.unique⟩,
      h.capacity⟩
  · rintro ⟨l, cap⟩
    obtain ⟨bid, ask⟩ := valid.mp l.valid
    obtain ⟨bs, as_, spread⟩ := sorted.mp l.sorted
    have unique := l.unique
    rw [entry_ids] at unique
    exact ⟨bid, ask, bs, as_, unique, cap, spread⟩

theorem Layout.left {cfg : Config} {es rest : List Entry} (h : Layout cfg (es ++ rest)) :
    Layout cfg es := by
  have sub := List.sublist_append_left es rest
  exact ⟨fun x hx => h.valid x (sub.subset hx), h.sorted.sublist sub,
    (sub.map _).nodup h.unique⟩

private theorem nodup_snoc (xs : List Nat) (id : Nat) :
    (xs ++ [id]).Nodup ↔ xs.Nodup ∧ id ∉ xs := by
  rw [List.perm_append_comm.nodup_iff]
  simp [and_comm]

theorem Layout.append_iff {cfg : Config} {s : Book} (h : Layout cfg s.entries) (e : Entry) :
    Layout cfg (s.entries ++ [e]) ↔
      entryValid cfg e ∧ (∀ x ∈ s.entries, entryBefore x e) ∧ e.order.id ∉ s.ids := by
  constructor
  · intro ext
    refine ⟨ext.valid e (by simp), ?_, ?_⟩
    · exact fun x hx => (List.pairwise_append.mp ext.sorted).2.2 x hx e (by simp)
    · have ids := ext.unique
      rw [List.map_append, List.map_singleton, entry_ids, nodup_snoc] at ids
      exact ids.2
  · rintro ⟨valid, order, fresh⟩
    constructor
    · intro x hx
      rcases List.mem_append.mp hx with left | right
      · exact h.valid x left
      · simpa [List.mem_singleton.mp right] using valid
    · rw [List.pairwise_append]
      exact ⟨h.sorted, List.pairwise_singleton .., by simpa using order⟩
    · rw [List.map_append, List.map_singleton, nodup_snoc]
      exact ⟨h.unique, by rwa [entry_ids]⟩

end Mazesoba
