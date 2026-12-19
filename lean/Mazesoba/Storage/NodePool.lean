import Mazesoba.Storage.Arena

/-! An arena owns one live slot per node of the forest. Slots are interchangeable
under consistent renaming. The executable model chooses a prefix on release,
and release_many covers any permutation of the live assignment. -/

namespace Mazesoba.Storage.Arena

def releaseMany (heap : Pool) : List Nat → Option Pool
  | [] => some heap
  | i :: is => (heap.release i).bind fun next => releaseMany next is

/-- The free stack may receive any distinct slots removed by merges and
root contraction. Reacquiring them in reverse restores the original pool. -/
theorem release_many {n : Nat} {pool : Pool} {gone left : List Nat}
    (ok : Pool.OK n pool (gone ++ left)) :
    ∃ next, releaseMany pool gone = some next ∧ Pool.OK n next left ∧
      acquireMany n gone.length next = some (gone.reverse, pool) := by
  induction gone generalizing pool with
  | nil => exact ⟨pool, rfl, ok, rfl⟩
  | cons i is ih =>
    rw [List.cons_append] at ok
    obtain ⟨p', drop, valid, take⟩ := Pool.release_ok ok List.mem_cons_self
    rw [List.erase_cons_head] at valid
    obtain ⟨next, more, post, undo⟩ := ih valid
    have last (k : Nat) (fromHeap : Pool) (xs : List Nat)
        (he : acquireMany n k fromHeap = some (xs, p')) :
        acquireMany n (k+1) fromHeap = some (xs ++ [i], pool) := by
      induction k generalizing fromHeap xs with
      | zero =>
        rw [acquireMany] at he
        cases he
        simp [acquireMany, take]
      | succ k rec =>
        rw [acquireMany] at he ⊢
        cases first : fromHeap.acquire n with
        | none => rw [first] at he; contradiction
        | some pair =>
          obtain ⟨j, tail⟩ := pair
          rw [first] at he
          obtain ⟨⟨ys, after⟩, step, eq⟩ := Option.map_eq_some.mp he
          cases eq
          simp [rec _ _ step]
    exact ⟨next, by simp [releaseMany, drop, more], post,
      by rw [List.reverse_cons]; exact last _ _ _ undo⟩

structure State where
  pool : Pool := .clear
  live : List Nat := []
  deriving Repr

namespace State

structure OK (cap : Nat) (a : State) (nodes : Nat) : Prop where
  slots : Pool.OK cap a.pool a.live
  count : a.live.length = nodes

def reserve (a : State) (cap target : Nat) :=
  if a.live.length ≤ target then
    (acquireMany cap (target-a.live.length) a.pool).map fun (fresh, pool) =>
      State.mk pool (fresh ++ a.live)
  else none

def release (a : State) (target : Nat) :=
  if target ≤ a.live.length then
    let k := a.live.length - target
    (releaseMany a.pool (a.live.take k)).map fun pool => State.mk pool (a.live.drop k)
  else none

variable {a : State} {cap nodes target : Nat}

theorem clear_ok (cap : Nat) : OK cap {} 0 := ⟨Pool.clear_ok _, rfl⟩

theorem OK.size (ok : OK cap a nodes) : a.pool.size = nodes := ok.slots.size.trans ok.count

theorem reserve_ok (ok : OK cap a nodes) (inc : nodes ≤ target) (room : target ≤ cap) :
    ∃ out, a.reserve cap target = some out ∧ OK cap out target ∧
      a.live.IsSuffix out.live := by
  have before := ok.count
  obtain ⟨xs, finalPool, done, len, valid⟩ :=
    batch (k := target - a.live.length) ok.slots (by omega)
  refine ⟨⟨finalPool, xs ++ a.live⟩, ?_, ⟨valid, ?_⟩, xs, rfl⟩
  · rw [reserve, if_pos (by omega), done]; rfl
  · change (xs ++ a.live).length = target
    rw [List.length_append, len]; omega

theorem release_ok (ok : OK cap a nodes) (dec : target ≤ nodes) :
    ∃ out, a.release target = some out ∧ OK cap out target ∧
      out.live.IsSuffix a.live ∧
      acquireMany cap (nodes-target) out.pool =
        some ((a.live.take (nodes-target)).reverse, a.pool) := by
  have before := ok.count
  let k := a.live.length - target
  have valid : Pool.OK cap a.pool (a.live.take k ++ a.live.drop k) := by
    rw [List.take_append_drop]; exact ok.slots
  obtain ⟨pool, done, slots, undo⟩ := release_many valid
  refine ⟨⟨pool, a.live.drop k⟩, ?_, ⟨slots, ?_⟩, ⟨a.live.take k, List.take_append_drop ..⟩, ?_⟩
  · rw [release, if_pos (by omega)]
    simp only [← show k = a.live.length - target from rfl, done]
    rfl
  · change (a.live.drop k).length = target
    rw [List.length_drop]; unfold k; omega
  · rw [List.length_take, Nat.min_eq_left (by unfold k; omega)] at undo
    rw [← before]
    exact undo

theorem address {slot : Nat} (ok : OK cap a nodes) (hi : cap ≤ sentinel)
    (mem : slot ∈ a.live) : a.pool.live slot ∧ slot < cap ∧ slot < sentinel :=
  ⟨ok.slots.live_iff.mpr mem, ok.slots.safe hi mem⟩

end State

end Mazesoba.Storage.Arena
