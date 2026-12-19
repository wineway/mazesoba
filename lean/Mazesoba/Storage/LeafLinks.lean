import Mazesoba.Storage.Fifo
import Mazesoba.Storage.LeafRepair

/-! Maintain both endpoints and a bidirectional chain of leaf names.
Names are local to a tree. A fresh name can be chosen below the new leaf
count even when the chain is sparse. The shared arena accounts for the
actual node slots independently. -/

namespace Mazesoba.Storage

namespace Fifo

open Chain

def spliceAfter (q : Fifo) (prev : Option Nat) (x : Nat) : Fifo :=
  let next := q.next.read prev
  ⟨(q.next.set prev (some x)).set (some x) next,
    (q.prev.set next (some x)).set (some x) prev⟩

variable {q : Fifo} {l r : List Nat} {x : Nat}

theorem boundary (ok : OK q (l ++ r)) (unique : (l ++ r).Nodup) :
    q.next.read l.getLast? = r.head? := by
  cases last : l.getLast? with
  | none =>
    rw [List.getLast?_eq_none_iff.mp last] at ok
    simpa using ok.head
  | some a =>
    obtain ⟨xs, rfl⟩ := List.getLast?_eq_some_iff.mp last
    simp only [List.append_assoc, List.singleton_append] at ok unique
    exact (neighbors ok unique).2

theorem splice_ok (ok : OK q (l ++ r)) (fresh : (l ++ x :: r).Nodup) :
    OK (q.spliceAfter l.getLast? x) (l ++ x :: r) := by
  have unique := List.nodup_cons.mp (List.perm_middle.nodup fresh)
  have old (i : Option Nat) (live : Source (l ++ x :: r) i) (ne : i ≠ some x) :
      Source (l ++ r) i := by
    cases i with
    | none => trivial
    | some j => simpa [Source, show j ≠ x by simpa using ne] using live
  constructor
  · intro i live
    simp only [spliceAfter, Pointers.read_set, splice fresh, boundary ok unique.2]
    by_cases ne : i = some x
    · simp [ne]
    · rw [ok.forward i (old i live ne)]
  · intro i live
    simp only [spliceAfter, Pointers.read_set, splice_back fresh, boundary ok unique.2]
    by_cases ne : i = some x
    · simp [ne]
    · rw [ok.backward i (old i live ne)]

end Fifo

namespace Tree

structure ChainState where
  names : List Nat := []
  links : Fifo := {}
  deriving Repr

namespace ChainState

structure OK (c : ChainState) (n : Nat) : Prop where
  count : c.names.length = n
  unique : c.names.Nodup
  linked : Fifo.OK c.links c.names

theorem blank : OK {} 0 := ⟨rfl, List.nodup_nil, Fifo.blank⟩

variable {c : ChainState} {n i x : Nat} {xs ys : List Nat}

def fresh (ids : List Nat) :=
  (List.range (ids.length+1)).find? fun i => decide (i ∉ ids)

theorem fresh_ok (ids : List Nat) :
    ∃ x, fresh ids = some x ∧ x ∉ ids ∧ x ≤ ids.length := by
  unfold fresh
  cases e : (List.range (ids.length+1)).find? (fun i => decide (i ∉ ids)) with
  | none =>
    have sub : List.range (ids.length+1) ⊆ ids := fun i mem => by
      simpa using List.find?_eq_none.mp e i mem
    have card := subset_length List.nodup_range sub
    simp at card
    omega
  | some x =>
    have lt := List.mem_range.mp (List.mem_of_find?_eq_some e)
    exact ⟨x, rfl, by simpa using List.find?_some e, by omega⟩

def insert (c : ChainState) (i x : Nat) :=
  let l := c.names.take i
  let r := c.names.drop i
  ChainState.mk (l ++ x :: r) (c.links.spliceAfter l.getLast? x)

theorem insert_ok (ok : OK c n) (new : x ∉ c.names) (i : Nat) :
    OK (c.insert i x) (n+1) := by
  have unique : (c.names.take i ++ x :: c.names.drop i).Nodup := by
    apply List.perm_middle.symm.nodup
    rw [List.take_append_drop]
    exact List.nodup_cons.mpr ⟨new, ok.unique⟩
  refine ⟨?_, unique, Fifo.splice_ok (by rw [List.take_append_drop]; exact ok.linked) unique⟩
  simp only [insert, List.length_append, List.length_take, List.length_cons, List.length_drop,
    ok.count]
  omega

def unlink (c : ChainState) (i : Nat) : Option ChainState :=
  c.names[i]?.map fun name => ⟨c.names.erase name, c.links.unlink name⟩

theorem unlink_ok (ok : OK c (n+1)) (live : i ≤ n) :
    ∃ out, c.unlink i = some out ∧ OK out n := by
  have len := ok.count
  have pos : i < c.names.length := by omega
  have mem := List.getElem_mem pos
  have size := (List.perm_cons_erase mem).length_eq
  rw [List.length_cons] at size
  rw [unlink, List.getElem?_eq_getElem pos]
  refine ⟨_, rfl, ?_, ok.unique.sublist List.erase_sublist,
    Fifo.unlink_ok ok.linked ok.unique mem⟩
  dsimp only
  omega

/-- Number of leaves before the first changed occupancy. -/
def common : List Nat → List Nat → Nat
  | a::as, b::bs => if a = b then common as bs + 1 else 0
  | _, _ => 0

theorem common_first (pre xs ys : List Nat) {a b : Nat} (diff : a ≠ b) :
    common (pre ++ a :: xs) (pre ++ b :: ys) = pre.length := by
  induction pre with
  | nil => simp [common, diff]
  | cons _ _ ih => simp [common, ih]

end ChainState
end Tree
end Mazesoba.Storage
