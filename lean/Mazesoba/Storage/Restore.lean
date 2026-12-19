import Mazesoba.Storage.Sequence

namespace Mazesoba.Storage

variable {p : Policy} {cfg : Config} {s : Book} {b : Impl p cfg.priceWidth}

def loadEntry (cfg : Config) (b : Impl p cfg.priceWidth) (prev : Option Entry) (e : Entry) :
    Option (Except SnapshotError (Impl p cfg.priceWidth)) :=
  match direction e.side with
  | none => some (.error .invalid_order)
  | some d =>
    if ¬ e.order.Valid cfg then some (.error .invalid_order)
    else if follows prev d e.order = false then some (.error .invalid_ordering)
    else if spreadCheck (b.best .buy) d e.order = false then some (.error .crossed_book)
    else
      match Id.lookupUsing b.fields.count p cfg.capacity b.ids e.order.id (mixId e.order.id) with
      | none => none
      | some (.hit _) => some (.error .duplicate_id)
      | some (.miss a) => (rest cfg b d e.order a).map Except.ok

theorem load_entry_ok (r : Rep cfg b s) (room : s.size < cfg.capacity) (e : Entry) :
    match checkEntry cfg s e with
    | .error err => loadEntry cfg b s.entries.getLast? e = some (.error err)
    | .ok next =>
      ∃ out, loadEntry cfg b s.entries.getLast? e = some (.ok out) ∧ Rep cfg out next ∧
        next.entries = s.entries ++ [e] := by
  obtain ⟨byte, o⟩ := e
  cases dir : direction byte with
  | none => simp [checkEntry, loadEntry, dir]
  | some d =>
    have eq := valid_direction dir
    subst byte
    by_cases valid : o.Valid cfg
    · simp only [loadEntry, checkEntry, direction_byte, valid, not_true_eq_false, if_false,
        previous_ok r.wf, Id.Fields.ordinary r.fields r.ids]
      cases ordered : inSequence s d o with
      | false => rfl
      | true =>
        rw [(observe_rep r).best, spread_ok r.wf ordered]
        cases spread : uncrossed s d o with
        | false => rfl
        | true =>
          by_cases dup : o.id ∈ s.ids
          · obtain ⟨_, _, _, hit⟩ := r.hit dup
            simp [hit, dup]
          obtain ⟨a, miss, v⟩ := r.fresh dup
          have clear : ∀ y ∈ s.side d.flip, before d o.price y.price = false := by
            simpa only [uncrossed, List.all_eq_true, Bool.not_eq_true'] using spread
          obtain ⟨out, done, post⟩ := rest_ok r clear valid dup room v
          rw [snoc_ordered ordered] at post
          simp only [Bool.true_eq_false, if_false, if_neg dup]
          exact ⟨out, by simp [miss, done], post, snoc_entries s d o ordered⟩
    · simp [loadEntry, checkEntry, valid]

def loadEntries (cfg : Config) (b : Impl p cfg.priceWidth) (prev : Option Entry) :
    List Entry → Option (SnapshotError × Impl p cfg.priceWidth)
  | [] => some (.none, b)
  | e :: es =>
    match loadEntry cfg b prev e with
    | none => none
    | some (.error err) => some (err, .init p cfg.priceWidth)
    | some (.ok next) => loadEntries cfg next (some e) es

/-- Every successful prefix has room for its next entry. The first failing
entry clears all pools, caches, bitmaps and sparse trees. -/
theorem load_entries_ok (r : Rep cfg b s) (es : List Entry)
    (room : s.size + es.length ≤ cfg.capacity) :
    match scan cfg s es with
    | .error err =>
      loadEntries cfg b s.entries.getLast? es = some (err, .init p cfg.priceWidth)
    | .ok next =>
      ∃ out, loadEntries cfg b s.entries.getLast? es = some (.none, out) ∧ Rep cfg out next := by
  induction es generalizing b s with
  | nil => exact ⟨b, rfl, r⟩
  | cons e es ih =>
    rw [List.length_cons] at room
    have one := load_entry_ok r (by omega) e
    rw [scan, loadEntries]
    cases he : checkEntry cfg s e with
    | error err =>
      rw [he] at one
      rw [one]
    | ok next =>
      rw [he] at one
      obtain ⟨out, loaded, post, entries⟩ := one
      have count := congrArg List.length entries
      simp only [length_entries, List.length_append, List.length_singleton] at count
      have rec := ih post (by omega)
      rw [entries, List.getLast?_append] at rec
      rw [loaded]
      exact rec

def restore (cfg : Config) (b : Impl p cfg.priceWidth) (snap : Snapshot) :
    Option (SnapshotError × Impl p cfg.priceWidth) :=
  if b.orders.size ≠ 0 then some (.not_empty, b)
  else if snap.meta ≠ {Impl.metadata cfg b with count := snap.meta.count} then
    some (.incompatible, b)
  else if snap.entries.length ≠ snap.meta.count ∨ snap.entries.length > cfg.capacity then
    some (.invalid_count, b)
  else loadEntries cfg b none snap.entries

theorem empty_iff (s : Book) : s.size = 0 ↔ s = empty := by
  cases s
  simp [Book.size, empty]

theorem restore_refines (r : Rep cfg b s) (snap : Snapshot) :
    ∃ out, restore cfg b snap = some ((Mazesoba.restore cfg s snap).1, out) ∧
      Rep cfg out (Mazesoba.restore cfg s snap).2 := by
  have meta : {Impl.metadata cfg b with count := snap.meta.count} = header cfg snap.meta.count := rfl
  rw [restore, r.size, meta, Mazesoba.restore]
  simp only [ne_eq, empty_iff]
  by_cases target : s = empty
  · subst s
    simp only [not_true_eq_false, if_false]
    split
    · exact ⟨b, rfl, r⟩
    · split
      · exact ⟨b, rfl, r⟩
      next within =>
        have room : empty.size + snap.entries.length ≤ cfg.capacity := by
          simp only [empty, Book.size, List.length_nil]; omega
        have proof := load_entries_ok r _ room
        cases scanEq : scan cfg empty snap.entries with
        | error err =>
          rw [scanEq] at proof
          exact ⟨_, proof, init_rep r.policy⟩
        | ok next =>
          rw [scanEq] at proof
          exact proof
  · simp only [if_pos target]
    exact ⟨b, rfl, r⟩

theorem restore_unchanged (r : Rep cfg b s) (snap : Snapshot)
    (failed : (Mazesoba.restore cfg s snap).1 ≠ .none) :
    ∃ out, restore cfg b snap = some ((Mazesoba.restore cfg s snap).1, out) ∧ Rep cfg out s := by
  obtain ⟨out, he, post⟩ := restore_refines r snap
  rw [restore_failure_unchanged cfg s snap failed] at post
  exact ⟨out, he, post⟩

theorem migrate {q : Policy} (r : Rep cfg b s) (valid : q.OK cfg) :
    ∃ snap out, Impl.snapshot cfg b = some snap ∧
      restore cfg (.init q cfg.priceWidth) snap = some (.none, out) ∧ Rep cfg out s := by
  obtain ⟨out, he, post⟩ := restore_refines (init_rep valid) (capture cfg s)
  rw [restore_capture r.wf] at he post
  exact ⟨_, out, (observe_rep r).capture, he, post⟩

end Mazesoba.Storage
