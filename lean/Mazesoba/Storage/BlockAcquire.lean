import Mazesoba.Storage.BlockArena

/-! Try the FIFO tail's block first. Empty blocks, then unopened
blocks, precede borrowing from the lowest partial block. -/

namespace Mazesoba.Storage.Blocks.Arena

variable {s x : Nat} {a : Arena} {xs : List Nat} {tail : Option Nat}

/-- Even one order per price cannot strand capacity. When no whole
block is available, a missing slot forces a nonempty bitmap. -/
theorem borrow_ok (ok : OK s a xs) (small : s ≤ sentinel) (room : xs.length < s)
    (full : a.unused = width s) (busy : a.empty = []) :
    ∃ i, a.bits.best .sell (width s) = some i ∧ i ∈ a.support s ∧
      ∀ j ∈ a.support s, i ≤ j := by
  have needed : a.support s ≠ [] := by
    intro empty
    have all : List.range s ⊆ xs := by
      intro y hy
      have bound := List.mem_range.mp hy
      have used : y/8 < a.unused := by rw [full, width]; omega
      apply Classical.byContradiction
      intro missing
      have bit := (ok.masks _ used (y%8)).mpr
        ⟨by omega, by omega, by rwa [Nat.div_add_mod]⟩
      have nz : a.mask (y/8) ≠ 0 := by intro e; simp [e] at bit
      have taken : a.mask (y/8) ≠ valid s (y/8) := by
        intro e
        have := (ok.stack _).mpr ⟨used, e⟩
        simp [busy] at this
      have := mem_support.mpr ⟨used, nz, taken⟩
      simp [empty] at this
    have := subset_length List.nodup_range all
    rw [List.length_range] at this
    omega
  rw [ok.tracks.best small ok.bound]
  have sorted : (a.support s).Pairwise (· < ·) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  cases eq : a.support s with
  | nil => contradiction
  | cons i is =>
    rw [eq] at sorted
    refine ⟨i, rfl, List.mem_cons_self, ?_⟩
    intro j mem
    rcases List.mem_cons.mp mem with rfl | lt
    · exact Nat.le_refl _
    exact Nat.le_of_lt ((List.pairwise_cons.mp sorted).1 _ lt)

def fallback (a : Arena) (s : Nat) : Option (Nat × Arena) :=
  match a.empty with
  | i :: stack => some (a.start s i a.unused stack)
  | [] =>
    if a.unused = width s then (a.bits.best .sell (width s)).map (a.take s)
    else some (a.start s a.unused (a.unused+1) [])

def acquire (a : Arena) (s : Nat) (tail : Option Nat) : Option (Nat × Arena) :=
  match tail with
  | some t => if a.mask (t/8) ≠ 0 then some (a.take s (t/8)) else a.fallback s
  | none => a.fallback s

theorem fallback_ok (ok : OK s a xs) (small : s ≤ sentinel) (room : xs.length < s) :
    ∃ x out, a.fallback s = some (x, out) ∧ OK s out (x :: xs) ∧ x ∉ xs ∧ x < s := by
  rw [fallback]
  cases eq : a.empty with
  | cons i stack =>
    have mem : i ∈ a.empty := by rw [eq]; exact List.mem_cons_self
    have opened := ((ok.stack _).mp mem).1
    have once := ok.once
    rw [eq, List.nodup_cons] at once
    have rest (j : Nat) : j ∈ stack ↔ j ∈ a.empty ∧ j ≠ i := by
      rw [eq, List.mem_cons]
      by_cases hit : j = i <;> simp [hit, once.1]
    exact ⟨_, _, rfl, start_ok ok (Nat.lt_of_lt_of_le opened ok.bound)
      (Nat.le_of_lt opened) (by omega) (Or.inr mem) once.2 rest⟩
  | nil =>
    by_cases full : a.unused = width s
    · obtain ⟨i, best, mem, _⟩ := borrow_ok ok small room full eq
      simp only [if_pos full, best, Option.map_some]
      exact ⟨_, _, rfl, take_ok ok mem⟩
    · have lt := Nat.lt_of_le_of_ne ok.bound full
      simp only [if_neg full]
      exact ⟨_, _, rfl, start_ok ok lt (Nat.le_refl _) (by omega)
        (Or.inl rfl) (by simp) (by simp [eq])⟩

theorem acquire_ok (ok : OK s a xs) (small : s ≤ sentinel) (room : xs.length < s)
    (linked : ∀ t, tail = some t → t ∈ xs) :
    ∃ x out, a.acquire s tail = some (x, out) ∧ OK s out (x :: xs) ∧ x ∉ xs ∧ x < s := by
  cases tail with
  | none => exact fallback_ok ok small room
  | some t =>
    have live := linked _ rfl
    simp only [acquire]
    split
    next nz =>
      have mem := mem_support.mpr ⟨(ok.placed _ live).2, nz, ok.occupied live⟩
      exact ⟨_, _, rfl, take_ok ok mem⟩
    · exact fallback_ok ok small room

theorem same_block (ok : OK s a xs) (live : x ∈ xs) (space : a.mask (x/8) ≠ 0) :
    ∃ y out, a.acquire s (some x) = some (y, out) ∧ y/8 = x/8 ∧ y ∉ xs := by
  obtain ⟨block, _, fresh, _⟩ := (ok.masks _ (ok.placed _ live).2).take space
  simp only [acquire, space, ne_eq, not_false_eq_true, if_true]
  exact ⟨_, _, rfl, block, fresh⟩

end Mazesoba.Storage.Blocks.Arena
