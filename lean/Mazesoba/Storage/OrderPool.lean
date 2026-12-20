import Mazesoba.Storage.Pool
import Mazesoba.Storage.SharedPool

/-! Orders have two storage policies in this model. The price level
pool and node arena retain their original stack discipline. -/

namespace Mazesoba.Storage

inductive OrderPool where
  | flat (p : Pool)
  | shared (p : SharedPool)
  deriving Repr

namespace OrderPool

def init (kind : OrderStorage) (n : Nat) : OrderPool :=
  match kind with
  | .flat => .flat .clear
  | .shared k => .shared { limit := (OrderStorage.shared k).slots n }

def size : OrderPool → Nat
  | .flat p => p.size
  | .shared p => p.count

def live (os : OrderPool) (x : Nat) : Bool :=
  match os with
  | .flat p => p.live x
  | .shared p => p.live x

def acquire (os : OrderPool) (n : Nat) (tail : Option Nat) : Option (Nat × OrderPool) :=
  match os with
  | .flat p => (p.acquire n).map fun (x,q) => (x, .flat q)
  | .shared p => (p.acquire tail).map fun (x,q) => (x, .shared q)

def release (os : OrderPool) (x : Nat) : Option OrderPool :=
  match os with
  | .flat p => (p.release x).map flat
  | .shared p => (p.release x).map shared

inductive OK : OrderStorage → Nat → OrderPool → List Nat → Prop where
  | flat {n p xs} (ok : Pool.OK n p xs) : OK .flat n (.flat p) xs
  | shared {k n p xs} (ok : SharedPool.OK ((OrderStorage.shared k).slots n) p xs)
      (limit : xs.length ≤ n) : OK (.shared k) n (.shared p) xs

variable {kind : OrderStorage} {n x : Nat} {os : OrderPool} {xs ys : List Nat}
  {tail : Option Nat}

theorem init_ok (kind : OrderStorage) (n : Nat) : OK kind n (init kind n) [] := by
  cases kind with
  | flat => exact .flat (Pool.clear_ok _)
  | shared k => exact .shared (SharedPool.clear_ok _) (Nat.zero_le _)

theorem OK.perm (h : OK kind n os xs) (perm : xs.Perm ys) : OK kind n os ys := by
  cases h with
  | flat ok => exact .flat (ok.perm perm)
  | shared ok cap => exact .shared (ok.perm perm) (by rw [← perm.length_eq]; exact cap)

theorem OK.size (h : OK kind n os xs) : os.size = xs.length := by
  cases h with
  | flat ok => exact ok.size
  | shared ok _ => exact ok.count

theorem OK.unique (h : OK kind n os xs) : xs.Nodup := by
  cases h with
  | flat ok => exact ok.unique
  | shared ok _ => exact ok.unique

theorem OK.live_iff (h : OK kind n os xs) : os.live x = true ↔ x ∈ xs := by
  cases h with
  | flat ok => exact ok.live_iff
  | shared ok _ => exact ok.live_iff

theorem OK.safe (h : OK kind n os xs) (small : kind.slots n ≤ sentinel) (mem : x ∈ xs) :
    x < kind.slots n ∧ x < sentinel := by
  cases h with
  | flat ok => exact ok.safe small mem
  | shared ok _ => exact ⟨ok.bound mem, Nat.lt_of_lt_of_le (ok.bound mem) small⟩

theorem acquire_ok (h : OK kind n os xs)
    (budget : n ≤ kind.slots n ∧ kind.slots n ≤ sentinel) (room : xs.length < n)
    (linked : ∀ t, tail = some t → t ∈ xs) :
    ∃ x out, os.acquire n tail = some (x, out) ∧ OK kind n out (x :: xs) ∧
      x ∉ xs ∧ x < kind.slots n := by
  cases h with
  | flat ok =>
    obtain ⟨x, p, eq, valid, fresh, safe⟩ := Pool.acquire_ok ok room
    exact ⟨x, .flat p, by simp [acquire, eq], .flat valid, fresh, safe⟩
  | shared ok _ =>
    obtain ⟨x, p, eq, valid, fresh, safe⟩ := SharedPool.acquire_ok ok budget.2
      (Nat.lt_of_lt_of_le room budget.1) linked
    exact ⟨x, .shared p, by simp [acquire, eq], .shared valid room, fresh, safe⟩

theorem release_ok (h : OK kind n os xs) (mem : x ∈ xs) :
    ∃ out, os.release x = some out ∧ OK kind n out (xs.erase x) := by
  cases h with
  | flat ok =>
    obtain ⟨p, eq, valid, _⟩ := Pool.release_ok ok mem
    exact ⟨.flat p, by simp [release, eq], .flat valid⟩
  | shared ok cap =>
    obtain ⟨p, eq, valid⟩ := SharedPool.release_ok ok mem
    have le := (List.perm_cons_erase mem).length_eq
    rw [List.length_cons] at le
    exact ⟨.shared p, by simp [release, eq], .shared valid (by omega)⟩

end OrderPool
end Mazesoba.Storage
