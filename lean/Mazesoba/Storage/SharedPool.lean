import Mazesoba.Storage.BlockAcquire

/-! The first removal from a full shared pool leaves the single
vacant lane reserved in its mask. A second removal flushes that lane
before freeing its own. The live count excludes the reservation. -/

namespace Mazesoba.Storage

structure SharedPool where
  limit : Nat
  arena : Blocks.Arena := {}
  count : Nat := 0
  vacancy : Option Nat := none
  deriving Repr

namespace SharedPool

structure OK (s : Nat) (p : SharedPool) (xs : List Nat) : Prop where
  budget : p.limit = s
  count : p.count = xs.length
  reserved : Blocks.Arena.OK s p.arena (p.vacancy.toList ++ xs)
  deferred : ∀ v, p.vacancy = some v → xs.length + 1 = s

/-- A reset drops the high-water mark, the stack, the deferred lane
and all bitmap words. It need not erase stale free-mask bytes. -/
def reset (p : SharedPool) : SharedPool :=
  {limit := p.limit, arena := {free := p.arena.free}}

def live (p : SharedPool) (x : Nat) :=
  decide (x < p.limit ∧ x/8 < p.arena.unused ∧
    (p.arena.mask (x/8)).testBit (x%8) = false ∧ p.vacancy ≠ some x)

def acquire (p : SharedPool) (tail : Option Nat) : Option (Nat × SharedPool) :=
  if p.limit ≤ p.count then none else
  match p.vacancy with
  | some v => some (v, {p with vacancy := none, count := p.count+1})
  | none => (p.arena.acquire p.limit tail).map fun (x, a) =>
    (x, {p with arena := a, count := p.count+1})

def release (p : SharedPool) (x : Nat) : Option SharedPool :=
  if p.live x then
    if p.count-1 = p.limit-1 then some {p with count := p.count-1, vacancy := some x}
    else
      let a := match p.vacancy with
        | none => p.arena
        | some v => p.arena.release p.limit v
      some {p with arena := a.release p.limit x, count := p.count-1, vacancy := none}
  else none

variable {p : SharedPool} {s x v : Nat} {xs ys : List Nat} {tail : Option Nat}

theorem clear_ok (s : Nat) : OK s { limit := s } [] :=
  ⟨rfl, rfl, Blocks.Arena.clear_ok s, by simp⟩

theorem reset_ok (p : SharedPool) : OK p.limit p.reset [] := by
  refine ⟨rfl, rfl, ⟨Nat.zero_le _, by simp [reset], by simp [reset],
    fun _ lt => absurd lt (Nat.not_lt_zero _), by simp [reset], by simp [reset], ?_⟩, by simp [reset]⟩
  exact Bitmap.Image.blank _

theorem OK.perm (ok : OK s p xs) (perm : xs.Perm ys) : OK s p ys :=
  ⟨ok.budget, ok.count.trans perm.length_eq, ok.reserved.perm (perm.append_left _),
    fun v eq => by rw [← perm.length_eq, ok.deferred v eq]⟩

theorem OK.unique (ok : OK s p xs) : xs.Nodup :=
  (List.pairwise_append.mp ok.reserved.unique).2.1

theorem OK.bound (ok : OK s p xs) (mem : x ∈ xs) : x < s :=
  (ok.reserved.placed _ (List.mem_append_right _ mem)).1

theorem OK.room (ok : OK s p xs) : xs.length ≤ s := by
  have sub : xs ⊆ List.range s := fun {_} mem => List.mem_range.mpr (ok.bound mem)
  simpa using subset_length ok.unique sub

theorem OK.live_iff (ok : OK s p xs) : p.live x = true ↔ x ∈ xs := by
  rw [live, decide_eq_true_eq, ok.budget, ← and_assoc, ← and_assoc]
  conv => lhs; lhs; rw [and_assoc, ok.reserved.live]
  have fresh : p.vacancy = some x → x ∉ xs := by
    intro eq
    have distinct := ok.reserved.unique
    simpa [eq, ok.unique] using distinct
  cases eq : p.vacancy with
  | none => simp
  | some y =>
    by_cases same : y = x
    · simp [same, fresh (by rw [eq, same])]
    · simp [same, Ne.symm same]

/-- The cached address is the only usable slot outside the live set. -/
theorem OK.sole_vacancy (ok : OK s p xs) (cached : p.vacancy = some v) :
    v < s ∧ v ∉ xs ∧ ∀ x, x < s → x ∉ xs → x = v := by
  have h := ok.reserved
  simp only [cached, Option.toList_some, List.cons_append, List.nil_append] at h
  have fresh := (List.nodup_cons.mp h.unique).1
  refine ⟨(h.placed v List.mem_cons_self).1, fresh, ?_⟩
  intro x bound missing
  apply Classical.byContradiction
  intro ne
  have unique : (x :: v :: xs).Nodup :=
    List.nodup_cons.mpr ⟨by simp [ne, missing], h.unique⟩
  have sub : (x :: v :: xs) ⊆ List.range s := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | old
    · exact List.mem_range.mpr bound
    exact List.mem_range.mpr (h.placed y old).1
  have := subset_length unique sub
  rw [List.length_cons, List.length_cons, List.length_range, ok.deferred _ cached] at this
  omega

theorem acquire_ok (ok : OK s p xs) (small : s ≤ sentinel) (room : xs.length < s)
    (linked : ∀ t, tail = some t → t ∈ xs) :
    ∃ x out, p.acquire tail = some (x, out) ∧ OK s out (x :: xs) ∧ x ∉ xs ∧ x < s := by
  have notFull : ¬ p.limit ≤ p.count := by rw [ok.count, ok.budget]; omega
  rw [acquire, if_neg notFull]
  have h := ok.reserved
  cases cached : p.vacancy with
  | some v =>
    obtain ⟨bound, fresh, _⟩ := ok.sole_vacancy cached
    simp only [cached, Option.toList_some, List.cons_append, List.nil_append] at h
    exact ⟨_, _, rfl, ⟨ok.budget, by simp [ok.count], h, by simp⟩, fresh, bound⟩
  | none =>
    simp only [cached, Option.toList_none, List.nil_append] at h
    obtain ⟨y, a, eq, valid, fresh, bound⟩ := Blocks.Arena.acquire_ok h small room linked
    rw [ok.budget, eq]
    refine ⟨_, _, rfl, ⟨rfl, ?_, ?_, ?_⟩, fresh, bound⟩
    · simp [ok.count]
    · exact valid
    · simp

theorem release_ok (ok : OK s p xs) (mem : x ∈ xs) :
    ∃ out, p.release x = some out ∧ OK s out (xs.erase x) := by
  have len : (xs.erase x).length + 1 = xs.length :=
    (List.perm_cons_erase mem).length_eq.symm
  have h := ok.reserved
  have size := ok.count
  have budget := ok.budget
  have bound := ok.bound mem
  rw [release, if_pos (ok.live_iff.mpr mem)]
  split
  next full =>
    have none : p.vacancy = Option.none := by
      cases eq : p.vacancy with
      | none => rfl
      | some v => have := ok.deferred _ eq; omega
    simp only [none, Option.toList_none, List.nil_append] at h
    refine ⟨_, rfl, ⟨budget, ?_, h.perm (List.perm_cons_erase mem), ?_⟩⟩
    · change p.count-1 = _; omega
    · intro _ _; omega
  next notFull =>
    have flushed : Blocks.Arena.OK s (match p.vacancy with
        | none => p.arena
        | some v => p.arena.release p.limit v) xs := by
      rw [budget]
      cases cached : p.vacancy with
      | none => simpa [cached] using h
      | some v =>
        simp only [cached, Option.toList_some, List.cons_append, List.nil_append] at h
        simpa only [List.erase_cons_head] using Blocks.Arena.release_ok h List.mem_cons_self
    refine ⟨_, rfl, ⟨budget, ?_, ?_, by simp⟩⟩
    · change p.count-1 = _; omega
    · have post := Blocks.Arena.release_ok flushed mem
      simpa [budget] using post

end SharedPool
end Mazesoba.Storage
