import Mazesoba.Storage.Ring

/-! A sparse encoding of the two bucket arrays. List order has no significance.
An absent address denotes an empty lane. Tags are projections of live cells. -/

namespace Mazesoba.Storage

structure Binding where
  id : Nat
  slot : Nat
  deriving DecidableEq, Repr

namespace Id
open Ring

structure Addr where
  group : Nat
  lane : Nat
  deriving DecidableEq, Repr

structure Cell where
  addr : Addr
  data : Binding
  deriving DecidableEq, Repr

abbrev Table := List Cell

def Addr.Inside (p : IdPolicy) (n : Nat) (a : Addr) : Prop :=
  a.group < p.groups n ∧ a.lane < p.lanes

def onPath (p : IdPolicy) (n : Nat) (x : Cell) (g : Nat) : Prop :=
  rank (p.groups n) (p.home n x.data.id) g < rank (p.groups n) (p.home n x.data.id) x.addr.group

instance (p : IdPolicy) (n : Nat) (x : Cell) (g : Nat) : Decidable (onPath p n x g) :=
  inferInstanceAs (Decidable (_ < _ : Prop))

def overflow (p : IdPolicy) (n : Nat) (xs : Table) (g : Nat) :=
  (xs.filter fun e => decide (onPath p n e g)).length

def ClearPath (p : IdPolicy) (n : Nat) (xs : Table) (id : Nat) (a : Addr) : Prop :=
  p = .linear → ∀ g, g < p.groups n → onPath p n ⟨a, id, 0⟩ g →
    (⟨g, 0⟩ : Addr) ∈ xs.map Cell.addr

structure Vacancy (p : IdPolicy) (n : Nat) (xs : Table) (id : Nat) (a : Addr) : Prop where
  inside : a.Inside p n
  free : a ∉ xs.map Cell.addr
  path : ClearPath p n xs id a

structure Sane (p : IdPolicy) (n : Nat) (xs : Table) : Prop where
  inside : ∀ x ∈ xs, x.addr.Inside p n
  unique : (xs.map Cell.addr).Nodup
  reach : ∀ x ∈ xs, ClearPath p n xs x.data.id x.addr

variable {p : IdPolicy} {n g id slot : Nat} {xs : Table} {x : Cell} {a : Addr}

theorem sane_empty (p : IdPolicy) (n : Nat) : Sane p n [] := by constructor <;> simp

def insert (xs : Table) (a : Addr) (id slot : Nat) : Table := ⟨a, id, slot⟩ :: xs

theorem insert_sane (h : Sane p n xs) (free : Vacancy p n xs id a) (s : Nat) :
    Sane p n (insert xs a id s) := by
  refine ⟨?_, List.nodup_cons.mpr ⟨free.free, h.unique⟩, ?_⟩
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | mem
    · exact free.inside
    exact h.inside y mem
  · intro y hy linear j hj path
    apply List.mem_cons_of_mem
    rcases List.mem_cons.mp hy with rfl | mem
    · exact free.path linear j hj path
    exact h.reach y mem linear j hj path

theorem counter_insert (p : IdPolicy) (n : Nat) (xs : Table) (x : Cell) (g : Nat) :
    overflow p n (x :: xs) g = overflow p n xs g + if onPath p n x g then 1 else 0 := by
  by_cases pass : onPath p n x g <;> simp [overflow, pass]

theorem counter_erase (p : IdPolicy) (n : Nat) (hx : x ∈ xs) (g : Nat) :
    overflow p n xs g = overflow p n (xs.erase x) g + if onPath p n x g then 1 else 0 := by
  rw [← counter_insert]
  exact ((List.perm_cons_erase hx).filter _).length_eq

theorem counter_bound (p : IdPolicy) {n : Nat} (le : xs.length ≤ n) (hn : n < 2^32) (g : Nat) :
    overflow p n xs g < 2^32 :=
  Nat.lt_of_le_of_lt (List.length_filter_le ..) (Nat.lt_of_le_of_lt le hn)

theorem counter_pos (hx : x ∈ xs) (path : onPath p n x g) : 0 < overflow p n xs g := by
  rw [counter_erase p n hx, if_pos path]
  omega

theorem saved_vacancy {m : Maker} {ys : Table}
    (v : Vacancy (.grouped m) n xs id a) (sub : ys ⊆ xs) :
    Vacancy (.grouped m) n ys id a := by
  refine ⟨v.inside, ?_, by simp [ClearPath]⟩
  intro mem
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp mem
  exact v.free (List.mem_map_of_mem (sub hz))

/-- Counting the lanes densely here avoids counting the four padding codes
in a packed grouped bucket. -/
theorem has_empty (p : IdPolicy) (hn : 0 < n) (hi : n < 2^32) (le : xs.length ≤ n) :
    ∃ a : Addr, a.Inside p n ∧ a ∉ xs.map Cell.addr := by
  apply Classical.byContradiction
  intro full
  have all : ∀ a : Addr, a.Inside p n → a ∈ xs.map Cell.addr := by
    intro a inside
    exact Classical.byContradiction (fun h => full ⟨a, inside, h⟩)
  let encode := fun a : Addr => a.group * p.lanes + a.lane
  have sub : List.range (p.groups n * p.lanes) ⊆ (xs.map Cell.addr).map encode := by
    intro i hi
    have bound := List.mem_range.mp hi
    refine List.mem_map.mpr ⟨⟨i / p.lanes, i % p.lanes⟩, all _ ?_, ?_⟩
    · cases p <;> simp only [Addr.Inside, IdPolicy.lanes] at * <;> omega
    · dsimp [encode]
      rw [Nat.mul_comm, Nat.div_add_mod]
  have h := subset_length List.nodup_range sub
  simp only [List.length_range, List.length_map] at h
  have size := (p.sizes hi).1
  omega

theorem linear_lane (h : Sane .linear n xs) (hx : x ∈ xs) : x.addr.lane = 0 :=
  Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (h.inside x hx).2)

end Id
end Mazesoba.Storage
