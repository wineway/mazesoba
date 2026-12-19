import Mazesoba.Proofs.Layout

namespace Mazesoba

variable {cfg : Config} {s : Book} {es : List Entry}

private theorem valid_direction {b : UInt8} {d : Side} (h : direction b = some d) :
    b = d.byte := by
  unfold direction at h
  split at h
  next zero => cases h; exact zero
  · split at h
    next one => cases h; exact one
    · contradiction

private theorem ordered_append (s : Book) (d : Side) (o : Order) :
    (∀ a ∈ s.entries, entryBefore a ⟨d.byte, o⟩) ↔
      inSequence s d o = true ∧ uncrossed s d o = true := by
  cases d <;> cases he : s.asks <;> simp [he, Book.entries, entryBefore, inSequence, uncrossed, Book.side, Side.flip,
    Side.byte, before, List.all_eq_true, or_imp, forall_and, and_comm, and_left_comm, and_assoc]

private theorem snoc_entries (s : Book) (d : Side) (o : Order)
    (ordered : inSequence s d o = true) :
    (snoc s d o).entries = s.entries ++ [⟨d.byte, o⟩] := by
  cases d with
  | sell => simp [snoc, Book.entries]
  | buy =>
    have noAsks : s.asks = [] := by simp [inSequence] at ordered; exact ordered.1
    simp [snoc, Book.entries, noAsks]

private theorem check_spec (h : Layout cfg s.entries) (e : Entry) :
    match checkEntry cfg s e with
    | .ok b => Layout cfg (s.entries ++ [e]) ∧ b.entries = s.entries ++ [e]
    | .error err => err ≠ .none ∧ ¬ Layout cfg (s.entries ++ [e]) := by
  obtain ⟨b, o⟩ := e
  cases dir : direction b with
  | none =>
    have bad : ¬ (b = 0 ∨ b = 1) := by
      rintro (rfl | rfl) <;> contradiction
    simp [checkEntry, dir, h.append_iff, entryValid, bad]
  | some d =>
    have eq := valid_direction dir
    subst b
    have byte : d.byte = 0 ∨ d.byte = 1 := by cases d <;> decide
    by_cases valid : o.Valid cfg
    · cases order : inSequence s d o with
      | false => simp [checkEntry, valid, order, h.append_iff, ordered_append]
      | true =>
        cases cross : uncrossed s d o with
        | false => simp [checkEntry, valid, order, cross, h.append_iff, ordered_append]
        | true =>
          by_cases live : o.id ∈ s.ids <;>
            simp [checkEntry, valid, order, cross, h.append_iff, ordered_append, entryValid,
              byte, live, snoc_entries s d o order]
    · simp [checkEntry, valid, h.append_iff, entryValid]

private theorem scan_spec (h : Layout cfg s.entries) (es : List Entry) :
    match scan cfg s es with
    | .ok b => Layout cfg (s.entries ++ es) ∧ b.entries = s.entries ++ es
    | .error err => err ≠ .none ∧ ¬ Layout cfg (s.entries ++ es) := by
  induction es generalizing s with
  | nil => simpa [scan] using h
  | cons e es ih =>
    have one := check_spec h e
    rw [scan]
    cases eq : checkEntry cfg s e with
    | error err =>
      rw [eq] at one
      obtain ⟨nonzero, bad⟩ := one
      refine ⟨nonzero, fun layout => bad ?_⟩
      exact Layout.left (rest := es) (by simpa using layout)
    | ok b =>
      rw [eq] at one
      obtain ⟨valid, entries⟩ := one
      have tail := ih (s := b) (by rwa [entries])
      simpa only [entries, List.append_assoc, List.singleton_append] using tail

private theorem scan_empty (cfg : Config) (es : List Entry) :
    match scan cfg empty es with
    | .ok b => Layout cfg es ∧ b.entries = es
    | .error err => err ≠ .none ∧ ¬ Layout cfg es := by
  exact scan_spec ((wf_iff_layout cfg empty).mp (empty_wf cfg)).1 es

theorem restore_failure_unchanged (cfg : Config) (s : Book) (snap : Snapshot)
    (failed : (restore cfg s snap).1 ≠ .none) :
    (restore cfg s snap).2 = s := by
  revert failed
  unfold restore
  split
  · simp
  · split
    · simp
    · split
      · simp
      · split <;> simp

theorem restore_iff_valid (cfg : Config) (snap : Snapshot) :
    (restore cfg empty snap).1 = .none ↔ ValidSnapshot cfg snap := by
  have scanOk := scan_empty cfg snap.entries
  simp only [restore, ne_eq, not_true_eq_false, if_false, ValidSnapshot]
  by_cases count : snap.entries.length = snap.meta.count
  · rw [count]
    split
    next mismatch => simp [mismatch]
    next compatible =>
      have eqH := Classical.byContradiction compatible
      rw [and_iff_right eqH]
      split
      next over => simp; omega
      next within =>
        cases eq : scan cfg empty snap.entries with
        | error err =>
          rw [eq] at scanOk
          obtain ⟨ne, bad⟩ := scanOk
          simp [ne, bad]
        | ok b =>
          rw [eq] at scanOk
          obtain ⟨layout, _⟩ := scanOk
          simp [layout]; omega
  · have wrong : snap.meta ≠ header cfg snap.entries.length := by
      intro h
      exact count (congrArg Header.count h).symm
    simp [count, wrong]
    split <;> simp

theorem restore_success {snap : Snapshot} {target : Book}
    (ok : restore cfg s snap = (.none, target)) :
    s = empty ∧ WF cfg target ∧ capture cfg target = snap := by
  unfold restore at ok
  split at ok
  · cases ok
  next he =>
    split at ok
    · cases ok
    next headerEq =>
      split at ok
      · cases ok
      next counts =>
        have scanOk := scan_empty cfg snap.entries
        cases eq : scan cfg empty snap.entries with
        | error err =>
          rw [eq] at scanOk ok
          cases ok
          exact False.elim (scanOk.1 rfl)
        | ok b =>
          rw [eq] at scanOk ok
          cases ok
          obtain ⟨layout, entries⟩ := scanOk
          have size : target.size = snap.entries.length := by rw [← entries, length_entries]
          refine ⟨by simpa using he, (wf_iff_layout ..).mpr ⟨by rwa [entries], by omega⟩, ?_⟩
          have meta := Classical.byContradiction headerEq
          rw [capture, size, show snap.entries.length = snap.meta.count by omega, ← meta, entries]

theorem restore_capture (h : WF cfg s) : restore cfg empty (capture cfg s) = (.none, s) := by
  have good := (wf_iff_layout ..).mp h
  have valid : ValidSnapshot cfg (capture cfg s) := by
    simp [capture, ValidSnapshot, good.1, good.2]
  have accepted := (restore_iff_valid ..).mpr valid
  cases eq : restore cfg empty (capture cfg s) with
  | mk err b =>
    rw [eq] at accepted
    change err = .none at accepted
    subst err
    have exactEntries := congrArg Snapshot.entries (restore_success eq).2.2
    have same : b = s := entries_injective exactEntries
    rw [same]

end Mazesoba
