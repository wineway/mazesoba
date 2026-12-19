import Mazesoba.Storage.Common

/-! The free stack is the walk of the reused link field. The untouched
suffix [unused, capacity) has never been acquired since the last clear. -/

namespace Mazesoba.Storage

structure Pool where
  unused : Nat
  free : List Nat
  deriving DecidableEq, Repr

namespace Pool

def clear : Pool := ⟨0, []⟩

def size (p : Pool) := p.unused - p.free.length

def live (p : Pool) (slot : Nat) := decide (slot < p.unused ∧ slot ∉ p.free)

def acquire (p : Pool) (n : Nat) : Option (Nat × Pool) :=
  if n ≤ p.size then none else
  match p.free with
  | [] => if p.unused < n then some (p.unused, ⟨p.unused+1, []⟩) else none
  | x :: xs => some (x, ⟨p.unused, xs⟩)

def release (p : Pool) (slot : Nat) : Option Pool :=
  if p.live slot then some ⟨p.unused, slot :: p.free⟩ else none

structure OK (n : Nat) (p : Pool) (slots : List Nat) : Prop where
  bound : p.unused ≤ n
  partition : (slots ++ p.free).Perm (List.range p.unused)

variable {p : Pool} {slots more : List Nat} {n slot : Nat}

theorem clear_ok (n : Nat) : OK n clear [] := ⟨Nat.zero_le _, .refl _⟩

theorem OK.perm (h : OK n p slots) (order : slots.Perm more) : OK n p more :=
  ⟨h.bound, (order.symm.append_right _).trans h.partition⟩

theorem OK.nodup (h : OK n p slots) : (slots ++ p.free).Nodup :=
  h.partition.symm.nodup List.nodup_range

theorem OK.unique (h : OK n p slots) : slots.Nodup :=
  h.nodup.sublist (List.sublist_append_left ..)

theorem OK.length (h : OK n p slots) : slots.length + p.free.length = p.unused := by
  simpa using h.partition.length_eq

theorem OK.size (h : OK n p slots) : p.size = slots.length := by
  have := h.length
  unfold Pool.size
  omega

theorem OK.room (h : OK n p slots) : slots.length ≤ n := by
  have := h.length
  have := h.bound
  omega

theorem OK.live_iff (h : OK n p slots) : p.live slot = true ↔ slot ∈ slots := by
  rw [live, decide_eq_true_eq]
  have both : slot ∈ slots ∨ slot ∈ p.free ↔ slot < p.unused := by
    rw [← List.mem_append, h.partition.mem_iff, List.mem_range]
  constructor
  · rintro ⟨lt, free⟩
    exact (both.mpr lt).resolve_right free
  · intro mem
    exact ⟨both.mp (.inl mem), fun dup => (List.pairwise_append.mp h.nodup).2.2
      slot mem slot dup rfl⟩

theorem OK.safe (h : OK n p slots) (le : n ≤ sentinel) (mem : slot ∈ slots) :
    slot < n ∧ slot < sentinel := by
  have lt := h.live_iff.mpr mem
  simp only [live, decide_eq_true_eq] at lt
  exact ⟨Nat.lt_of_lt_of_le lt.1 h.bound, Nat.lt_of_lt_of_le lt.1 (Nat.le_trans h.bound le)⟩

theorem acquire_ok (h : OK n p slots) (room : slots.length < n) :
    ∃ slot p', p.acquire n = some (slot, p') ∧ OK n p' (slot :: slots) ∧
      slot ∉ slots ∧ slot < n := by
  suffices ok : ∃ slot p', p.acquire n = some (slot, p') ∧ OK n p' (slot :: slots) by
    obtain ⟨a, next, eq, valid⟩ := ok
    have lt := valid.live_iff.mpr (List.mem_cons_self (a := a))
    simp only [live, decide_eq_true_eq] at lt
    exact ⟨a, next, eq, valid, (List.nodup_cons.mp valid.unique).1, Nat.lt_of_lt_of_le lt.1 valid.bound⟩
  have le := h.length
  rw [acquire, h.size, if_neg (Nat.not_le_of_lt room)]
  have old := h.partition
  cases free : p.free with
  | nil =>
    rw [free, List.length_nil] at le
    rw [free, List.append_nil] at old
    rw [if_pos (show p.unused < n by omega)]
    refine ⟨_, _, rfl, ⟨by dsimp; omega, ?_⟩⟩
    simp only [List.append_nil, List.range_succ]
    exact ((old.cons _).trans (List.perm_append_comm (l₁ := [p.unused])))
  | cons a xs =>
    rw [free] at old
    exact ⟨a, _, rfl, ⟨h.bound, List.perm_middle.symm.trans old⟩⟩

theorem release_ok (h : OK n p slots) (mem : slot ∈ slots) :
    ∃ p', p.release slot = some p' ∧ OK n p' (slots.erase slot) ∧
      p'.acquire n = some (slot, p) := by
  rw [release, if_pos (h.live_iff.mpr mem)]
  let next : Pool := ⟨p.unused, slot :: p.free⟩
  have perm := (List.perm_cons_erase mem).symm.append_right p.free
  have valid : OK n next (slots.erase slot) := ⟨h.bound, List.perm_middle.trans (perm.trans h.partition)⟩
  have less : (slots.erase slot).length < n := by
    have len := (List.perm_cons_erase mem).length_eq
    rw [List.length_cons] at len
    have := h.room
    omega
  exact ⟨next, rfl, valid, by rw [acquire, valid.size, if_neg (Nat.not_le_of_lt less)]⟩

end Pool
end Mazesoba.Storage
