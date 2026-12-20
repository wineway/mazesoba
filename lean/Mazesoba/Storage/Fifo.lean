import Mazesoba.Storage.Links

/-! A non-owning doubly linked queue. The forward endpoint is the head,
the backward endpoint the tail. Fields in released slots are unconstrained. -/

namespace Mazesoba.Storage

structure Pointers where
  start : Option Nat := none
  links : Std.TreeMap Nat (Option Nat) := {}
  deriving Repr

namespace Pointers

def read (a : Pointers) : Option Nat → Option Nat
  | none => a.start
  | some x => a.links.getD x none

def set (a : Pointers) (src dst : Option Nat) :=
  match src with
  | none => {a with start := dst}
  | some x => {a with links := a.links.insert x dst}

theorem read_set (a : Pointers) (src dst i : Option Nat) :
    (a.set src dst).read i = if i = src then dst else a.read i := by
  cases src with
  | none => cases i <;> rfl
  | some x =>
    cases i with
    | none => rfl
    | some y =>
      by_cases same : x = y
      · simp [set, read, Std.TreeMap.getD_insert, same]
      · simp [set, read, Std.TreeMap.getD_insert, same, Ne.symm same]

def walk (a : Pointers) (live : List Nat) : Nat → Option Nat → Option (List Nat)
  | _, none => some []
  | 0, some _ => none
  | k+1, some x =>
    if x ∈ live then (walk a live k (a.read (some x))).map (x :: ·) else none

theorem walk_eq (a : Pointers) (xs : List Nat)
    (linked : ∀ i ∈ xs, a.read (some i) = Chain.edge xs (some i))
    (fuel : Nat) (src : Option Nat) :
    a.walk xs fuel src = Chain.follow xs fuel src := by
  induction fuel generalizing src with
  | zero => cases src <;> rfl
  | succ k ih =>
    cases src with
    | none => rfl
    | some x =>
      rw [walk, Chain.follow]
      split
      next live => rw [linked _ live, ih]
      · rfl

end Pointers

structure Fifo where
  next : Pointers := {}
  prev : Pointers := {}
  deriving Repr

namespace Fifo

open Chain

def push (q : Fifo) (x : Nat) : Fifo :=
  let tail := q.prev.start
  ⟨(q.next.set tail (some x)).set (some x) none,
   (q.prev.set none (some x)).set (some x) tail⟩

def unlink (q : Fifo) (x : Nat) : Fifo :=
  let l := q.prev.read (some x)
  let r := q.next.read (some x)
  ⟨q.next.set l r, q.prev.set r l⟩

def Source (xs : List Nat) : Option Nat → Prop
  | none => True
  | some x => x ∈ xs

structure OK (q : Fifo) (xs : List Nat) : Prop where
  forward : ∀ src, Source xs src → q.next.read src = edge xs src
  backward : ∀ src, Source xs src → q.prev.read src = edge xs.reverse src

variable {q : Fifo} {xs l r : List Nat} {x : Nat} {src : Option Nat}

theorem blank : OK {} [] := by
  constructor <;> intro src live <;> cases src
  all_goals first | rfl | contradiction

theorem OK.head (ok : OK q xs) : q.next.start = xs.head? := ok.forward none True.intro

theorem OK.tail (ok : OK q xs) : q.prev.start = xs.getLast? :=
  (ok.backward none True.intro).trans (List.head?_reverse ..)

/-- A live order's two links determine whether removing it empties the
level. A cancellation need not reload the updated queue head. -/
theorem empty_after_unlink (ok : OK q xs) (live : x ∈ xs) :
    (q.unlink x).next.start = none ↔
      q.prev.read (some x) = none ∧ q.next.read (some x) = none := by
  have present : q.next.start ≠ none := by
    rw [ok.head]
    cases xs with
    | nil => contradiction
    | cons a as => simp
  change (q.next.set (q.prev.read (some x)) (q.next.read (some x))).read none = none ↔ _
  rw [Pointers.read_set]
  cases q.prev.read (some x) <;> simp [Pointers.read, present]

theorem push_ok (ok : OK q xs) (fresh : (xs ++ [x]).Nodup) :
    OK (q.push x) (xs ++ [x]) := by
  have old (i : Option Nat) (live : Source (xs ++ [x]) i) (ne : i ≠ some x) :
      Source xs i := by
    cases i with
    | none => trivial
    | some j => simpa [Source, show j ≠ x by simpa using ne] using live
  constructor
  · intro i live
    simp only [push, Pointers.read_set, append_tail fresh, ok.tail]
    by_cases ne : i = some x
    · simp [ne]
    · rw [ok.forward i (old i live ne)]
  · intro i live
    simp only [push, Pointers.read_set, splice_back (r := []) fresh, ok.tail,
      List.head?_nil, List.append_nil]
    by_cases ne : i = some x
    · simp [ne]
    · rw [ok.backward i (old i live ne)]

theorem neighbors (ok : OK q (l ++ x :: r)) (unique : (l ++ x :: r).Nodup) :
    q.prev.read (some x) = l.getLast? ∧ q.next.read (some x) = r.head? := by
  have live : Source (l ++ x :: r) (some x) := by simp [Source]
  rw [ok.backward _ live, ok.forward _ live, splice_back unique, splice unique,
    if_pos rfl, if_pos rfl]
  exact ⟨rfl, rfl⟩

/-- A maker is selected from the queue head, so its predecessor is known. -/
theorem head_prev (ok : OK q xs) (unique : xs.Nodup) (head : q.next.start = some x) :
    q.prev.read (some x) = none := by
  rw [ok.head] at head
  cases xs with
  | nil => contradiction
  | cons y ys =>
    simp only [List.head?_cons, Option.some.injEq] at head
    subst y
    exact (neighbors (l := []) (x := x) (r := ys) ok unique).1

theorem unlink_ok (ok : OK q xs) (unique : xs.Nodup) (mem : x ∈ xs) :
    OK (q.unlink x) (xs.erase x) := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp mem
  have side := neighbors ok unique
  have old (i : Option Nat) (live : Source ((l ++ x :: r).erase x) i) :
      Source (l ++ x :: r) i ∧ i ≠ some x := by
    cases i with
    | none => exact ⟨True.intro, by simp⟩
    | some j =>
      have both := unique.mem_erase_iff.mp live
      exact ⟨both.2, by simp [both.1]⟩
  constructor <;> intro i live <;> obtain ⟨was, ne⟩ := old i live
  · simp only [unlink, Pointers.read_set, side.1, side.2, ok.forward _ was,
      (Chain.unlink unique i ne).1]
  · simp only [unlink, Pointers.read_set, side.1, side.2, ok.backward _ was,
      (Chain.unlink unique i ne).2]

theorem traverse (ok : OK q xs) (unique : xs.Nodup) :
    q.next.walk xs xs.length q.next.start = some xs ∧
      q.prev.walk xs.reverse xs.length q.prev.start = some xs.reverse := by
  constructor
  · rw [Pointers.walk_eq _ _ (fun i live => ok.forward (some i) live), ok.head]
    exact walk unique
  · rw [Pointers.walk_eq _ _ (fun i live => ok.backward (some i) (List.mem_reverse.mp live)),
      ok.tail, ← List.head?_reverse]
    exact walk_reverse unique

/-- Store the endpoints and their order links under the level slot.
Opening a reused level ignores its old fields. -/
structure Table where
  atSlot : Std.TreeMap Nat Fifo := {}
  deriving Repr

def Table.get (t : Table) (slot : Nat) := t.atSlot.getD slot ({} : Fifo)

def Table.put (t : Table) (slot : Nat) (queue : Fifo) : Table :=
  ⟨t.atSlot.insert slot queue⟩

@[simp] theorem Table.get_put (t : Table) (slot : Nat) (q : Fifo) :
    (t.put slot q).get slot = q := by simp [Table.get, Table.put, Std.TreeMap.getD_insert]

theorem Table.other {i j : Nat} (t : Table) (q : Fifo) (ne : i ≠ j) :
    (t.put j q).get i = t.get i := by
  simp [Table.get, Table.put, Std.TreeMap.getD_insert, Ne.symm ne]

def Table.openLevel (t : Table) (pool : Pool) (level : Nat) : Fifo :=
  if pool.live level then t.get level else {}

def Table.push (t : Table) (pool : Pool) (level slot : Nat) :=
  t.put level ((t.openLevel pool level).push slot)

def Table.unlink (t : Table) (level slot : Nat) :=
  t.put level ((t.get level).unlink slot)

end Fifo
end Mazesoba.Storage
