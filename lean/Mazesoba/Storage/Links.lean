import Mazesoba.Storage.Pool

/-! One chain representation for order queues, the free stack and B+
leaf links. A request from none reads the head (tail when reversed).
A link to none terminates a walk. -/

namespace Mazesoba.Storage.Chain

def edge (xs : List Nat) : Option Nat → Option Nat
  | none => xs.head?
  | some i => ((xs.dropWhile (· != i)).tail).head?

def follow (xs : List Nat) : Nat → Option Nat → Option (List Nat)
  | _, none => some []
  | 0, some _ => none
  | fuel+1, some x =>
    if x ∈ xs then (follow xs fuel (edge xs (some x))).map (x :: ·) else none

variable {l r xs : List Nat} {x : Nat}

theorem edge_skip (r : List Nat) (absent : x ∉ l) :
    edge (l ++ r) (some x) = edge r (some x) := by
  rw [edge, edge, List.dropWhile_append_of_pos]
  intro a ha
  exact bne_iff_ne.mpr (by rintro rfl; contradiction)

theorem edge_here (r : List Nat) (absent : x ∉ l) :
    edge (l ++ x :: r) (some x) = r.head? := by
  rw [edge_skip _ absent]
  simp [edge, List.dropWhile_cons]

theorem prior_fresh (ok : (l ++ x :: r).Nodup) : x ∉ l :=
  fun mem => (List.pairwise_append.mp ok).2.2 x mem x List.mem_cons_self rfl

private theorem follow_suffix (ok : xs.Nodup) (eq : xs = l ++ r) :
    follow xs r.length r.head? = some r := by
  induction r generalizing l with
  | nil => rfl
  | cons x r ih =>
    have valid := ok
    rw [eq] at valid
    have mem : x ∈ xs := by rw [eq]; simp
    have next : edge xs (some x) = r.head? := by rw [eq, edge_here _ (prior_fresh valid)]
    have tail := ih (l := l ++ [x]) (by simpa)
    simp [follow, mem, next, tail]

theorem walk (ok : xs.Nodup) : follow xs xs.length (edge xs none) = some xs :=
  follow_suffix (l := []) ok rfl

theorem walk_reverse (ok : xs.Nodup) :
    follow xs.reverse xs.length (edge xs.reverse none) = some xs.reverse := by
  simpa using walk ((List.reverse_perm xs).symm.nodup ok)

/-- Only the predecessor's next field and the new node's link differ.
If there is no predecessor this updates the cached head. -/
theorem splice (ok : (l ++ x :: r).Nodup) (src : Option Nat) :
    edge (l ++ x :: r) src =
      if src = some x then r.head?
      else if src = l.getLast? then some x else edge (l ++ r) src := by
  cases src with
  | none =>
    cases l with
    | nil => rfl
    | cons y ys =>
      have ne : (y::ys).getLast? ≠ none := by simp
      simp [edge, Ne.symm ne]
  | some y =>
    by_cases target : y = x
    · subst y
      rw [if_pos rfl, edge_here r (prior_fresh ok)]
    rw [if_neg (by simp [target])]
    by_cases left : y ∈ l
    · obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp left
      have fresh := prior_fresh (List.pairwise_append.mp ok).1
      rw [List.append_assoc, List.cons_append, edge_here _ fresh,
        List.append_assoc, List.cons_append, edge_here _ fresh]
      cases b with
      | nil => simp
      | cons c cs =>
        have diff : (a ++ y :: c :: cs).getLast? ≠ some y := by
          rw [List.getLast?_append]
          have present : (y :: c :: cs).getLast? = (c :: cs).getLast? := by simp
          rw [present]
          cases h : (c::cs).getLast? with
          | none => simp at h
          | some j =>
            have uniq := (List.pairwise_append.mp (List.pairwise_append.mp ok).1).2.1
            have mem : j ∈ c::cs := by
              obtain ⟨l, he⟩ := List.getLast?_eq_some_iff.mp h
              rw [he]; simp
            simpa using (Ne.symm ((List.nodup_cons.mp uniq).1 ∘
              (fun e : y = j => e.symm ▸ mem)))
        rw [if_neg (Ne.symm diff)]
        rfl
    · have ne : l.getLast? ≠ some y := by
        intro he
        obtain ⟨a, eq⟩ := List.getLast?_eq_some_iff.mp he
        apply left
        rw [eq]; simp
      rw [if_neg (Ne.symm ne), edge_skip _ left, edge_skip _ left]
      simp [edge, List.dropWhile_cons, Ne.symm target]

/-- The reverse chain updates next.prev or the tail. -/
theorem splice_back (ok : (l ++ x :: r).Nodup) (src : Option Nat) :
    edge (l ++ x :: r).reverse src =
      if src = some x then l.getLast?
      else if src = r.head? then some x else edge (l ++ r).reverse src := by
  have rev := (List.reverse_perm _).symm.nodup ok
  simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append] at rev ⊢
  rw [splice rev, List.head?_reverse, List.getLast?_reverse]

theorem unlink (ok : (l ++ x :: r).Nodup) (src : Option Nat) (live : src ≠ some x) :
    let xs := l ++ x :: r
    edge (List.erase xs x) src =
        (if src = l.getLast? then r.head? else edge xs src) ∧
    edge (List.erase xs x).reverse src =
        (if src = r.head? then l.getLast? else edge xs.reverse src) := by
  dsimp only
  rw [List.erase_append_right _ (prior_fresh ok), List.erase_cons_head, splice ok, splice_back ok,
    if_neg live, if_neg live]
  have cut (a b : List Nat) (fresh : a.Nodup) (he : src = a.getLast?) : edge (a ++ b) src = b.head? := by
    rw [he]
    cases last : a.getLast? with
    | none => simp [List.getLast?_eq_none_iff.mp last, edge]
    | some y =>
      obtain ⟨p, eq⟩ := List.getLast?_eq_some_iff.mp last
      subst a
      rw [List.append_assoc, List.singleton_append, edge_here _ (prior_fresh fresh)]
  constructor
  · split
    next he => exact cut l r (List.pairwise_append.mp ok).1 he
    rfl
  · split
    next he =>
      rw [List.reverse_append, ← List.head?_reverse]
      have nd := (List.nodup_cons.mp (List.pairwise_append.mp ok).2.1).2
      exact cut _ _ ((List.reverse_perm _).symm.nodup nd) (by rwa [List.getLast?_reverse])
    rfl

theorem append_tail (ok : (xs ++ [x]).Nodup) (src : Option Nat) :
    edge (xs ++ [x]) src =
      if src = some x then none else if src = xs.getLast? then some x else edge xs src := by
  simpa using splice ok src

theorem free_stack {n : Nat} {p : Pool} (h : Pool.OK n p xs) :
    follow p.free p.free.length (edge p.free none) = some p.free :=
  walk (List.pairwise_append.mp h.nodup).2.1

end Mazesoba.Storage.Chain

namespace Mazesoba.Storage

theorem map_fetch {α β : Type} {get : β → Option α} {key : α → β} {xs : List α}
    (all : ∀ x ∈ xs, get (key x) = some x) : (xs.map key).mapM get = some xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have one := all a (by simp)
    have rest := ih (fun x hx => all _ (by simp [hx]))
    rw [List.map_cons, List.mapM_cons, one, rest]
    rfl

end Mazesoba.Storage
