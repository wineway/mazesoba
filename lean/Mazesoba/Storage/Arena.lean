import Mazesoba.Storage.Pool
import Mazesoba.Storage.Sparse

/-! A single sparse arena covers all roots. Charge every non-root at the
time it exists. An insertion never releases a node, even on a hit. -/

namespace Mazesoba.Storage

def Policy.trees (p : Policy) : Nat := if p.hybrid then 4 else 2

def Policy.capacity (p : Policy) (w : Width) (n : Nat) :=
  let m := p.kind.minimum w
  match p.kind with
  | .bplus => n / (m-1) + 3*p.trees + 2
  | .btree => n / m + p.trees + 2

namespace Arena

variable {p : Policy} {w : Width} {n : Nat} {zs : List (Sparse p w)}

def used (zs : List (Sparse p w)) := (zs.map fun z => z.root.nodes).sum
def entries (zs : List (Sparse p w)) := (zs.map fun z => z.rows.length).sum

theorem single {z : Sparse p w} (h : z.OK) :
    (p.kind.degree w - 1) * z.root.nodes ≤ z.rows.length + (p.kind.degree w - 1) := by
  have le := h.root.charge (Sparse.degree p w)
  rw [Nat.mul_sub, Nat.mul_one] at le
  rw [h.count]
  omega

theorem charge (h : ∀ z ∈ zs, z.OK) :
    (p.kind.degree w - 1) * used zs ≤ entries zs + (p.kind.degree w - 1) * zs.length := by
  induction zs with
  | nil => simp [used, entries]
  | cons z zs ih =>
    have total := ih (fun x hx => h x (by simp [hx]))
    have one := single (h z (by simp))
    change (p.kind.degree w-1) * (z.root.nodes + used zs) ≤
      (z.rows.length + entries zs) + (p.kind.degree w-1) * (zs.length + 1)
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega

theorem steady (h : ∀ z ∈ zs, z.OK) (len : zs.length ≤ p.trees) (le : entries zs ≤ n) :
    used zs ≤ n / (p.kind.degree w - 1) + p.trees := by
  have cost := charge h
  have wide := Sparse.degree p w
  have roots := Nat.mul_le_mul_left (p.kind.degree w-1) len
  suffices bound : used zs - p.trees ≤ n / (p.kind.degree w-1) by omega
  rw [Nat.le_div_iff_mul_le (by omega), Nat.mul_comm, Nat.mul_sub]
  omega

theorem spare (h : ∀ z ∈ zs, z.OK) (len : zs.length ≤ p.trees) (le : entries zs ≤ n) :
    used zs + 2 ≤ p.capacity w n := by
  have cap := steady h len le
  unfold Policy.capacity
  cases kind : p.kind <;> simp [kind, Kind.degree, Kind.sep] at cap ⊢ <;> omega

theorem addressable (p : Policy) (w : Width) (hi : n < 2^32) :
    p.capacity w n ≤ sentinel := by
  have small : p.trees ≤ 4 := by unfold Policy.trees; split <;> decide
  cases k : p.kind <;> cases w <;>
    simp [Policy.capacity, k, Kind.minimum, sentinel] <;> omega

/-- A checked allocator for an arbitrary high-water mark and free stack.
At split index j there are exactly origin+j live slots. -/
def acquireMany (n : Nat) : Nat → Pool → Option (List Nat × Pool)
  | 0, pool => some ([], pool)
  | k+1, pool =>
    match pool.acquire n with
    | none => none
    | some (slot, next) => (acquireMany n k next).map fun (more, done) => (slot::more, done)

theorem batch {pool : Pool} {live : List Nat} {k : Nat}
    (ok : Pool.OK n pool live) (room : live.length+k ≤ n) :
    ∃ slots finalPool, acquireMany n k pool = some (slots, finalPool) ∧ slots.length = k ∧
      Pool.OK n finalPool (slots ++ live) := by
  induction k generalizing pool live with
  | zero => exact ⟨[],pool,rfl,rfl,ok⟩
  | succ k ih =>
    obtain ⟨slot, next, eq, valid, _, _⟩ := Pool.acquire_ok ok (by omega)
    obtain ⟨more, last, steps, len, good⟩ := ih valid (by rw [List.length_cons]; omega)
    exact ⟨slot::more, last, by simp [acquireMany, eq, steps], by simp [len],
      good.perm List.perm_middle⟩

/-- Covers both root allocations even before the new level is inserted. -/
theorem root_split {pool : Pool} {live : List Nat} (ok : Pool.OK (p.capacity w n) pool live)
    (h : ∀ z ∈ zs, z.OK) (len : zs.length ≤ p.trees) (le : entries zs ≤ n)
    (same : live.length = used zs) :
    ∃ slots out, acquireMany (p.capacity w n) 2 pool = some (slots, out) ∧ slots.length = 2 ∧
      Pool.OK (p.capacity w n) out (slots ++ live) :=
  batch ok (by rw [same]; exact spare h len le)

/-- On descent each split adds one node, with no releases. At any
intermediate acquisition the post-split shape bounds the peak, including
a split on an existing price. -/
theorem descent {pool : Pool} {live : List Nat} {k : Nat} (ok : Pool.OK (p.capacity w n) pool live)
    (h : ∀ z ∈ zs, z.OK) (len : zs.length ≤ p.trees) (le : entries zs ≤ n)
    (peak : live.length + k ≤ used zs) :
    ∃ slots out, acquireMany (p.capacity w n) k pool = some (slots, out) ∧ slots.length = k ∧
      Pool.OK (p.capacity w n) out (slots ++ live) :=
  batch ok (by have := spare h len le; omega)

end Arena
end Mazesoba.Storage
