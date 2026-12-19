import Mazesoba.Storage.Dense

namespace Mazesoba.Storage

theorem ordered_ext {α : Type} {r : α → α → Prop} {as bs : List α}
    (anti : ∀ a b, r a b → r b a → False)
    (left : as.Pairwise r) (right : bs.Pairwise r)
    (same : ∀ a, a ∈ as ↔ a ∈ bs) : as = bs := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons b bs => have := (same b).mpr List.mem_cons_self; contradiction
  | cons a as ih =>
    cases bs with
    | nil => have := (same a).mp List.mem_cons_self; contradiction
    | cons b bs =>
      obtain ⟨first, l⟩ := List.pairwise_cons.mp left
      obtain ⟨second, r'⟩ := List.pairwise_cons.mp right
      have eq : a = b := by
        rcases List.mem_cons.mp ((same a).mp List.mem_cons_self) with e | h
        · exact e
        rcases List.mem_cons.mp ((same b).mpr List.mem_cons_self) with e | k
        · exact e.symm
        exact False.elim (anti a b (first b k) (second a h))
      subst b
      refine congrArg (List.cons a) (ih l r' ?_)
      intro x
      by_cases he : x = a
      · subst x
        exact iff_of_false (fun m => anti a a (first _ m) (first _ m))
          (fun m => anti a a (second _ m) (second _ m))
      simpa [he] using same x

namespace Bitmap

def stronger (d : Side) (a b : Nat) := ahead d a b ∧ a ≠ b

def lanes (d : Side) := if d = .buy then (List.range 64).reverse else List.range 64

theorem lane_mem {i : Nat} {d : Side} : i ∈ lanes d ↔ i < 64 := by
  cases d <;> simp [lanes]

theorem lanes_ordered (d : Side) : (lanes d).Pairwise (stronger d) := by
  have sorted : (List.range 64).Pairwise (· < ·) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    simpa
  cases d <;> simp only [lanes, stronger, ahead, List.pairwise_reverse,
    if_true, reduceCtorEq, if_false]
  · exact sorted.imp fun lt => ⟨Nat.le_of_lt lt, Ne.symm (Nat.ne_of_lt lt)⟩
  · exact sorted.imp fun lt => ⟨Nat.le_of_lt lt, Nat.ne_of_lt lt⟩

/-- Depth-first traversal in the order of the set bits of each word.
The membership test on entry lets empty subtrees terminate immediately. -/
def visit (d : Side) (m : Mark) : Nat → Nat → List Nat
  | 0, x => if m 0 x then [x] else []
  | h+1, pos =>
    if m (h+1) pos then (lanes d).flatMap fun j => visit d m h (64*pos+j)
    else []

theorem visit_mem {d : Side} {xs : List Nat} (h pos x : Nat) :
    x ∈ visit d (marked xs) h pos ↔ x ∈ xs ∧ group h x = pos := by
  induction h generalizing pos with
  | zero =>
    rw [visit]
    simp only [group_zero, occupied]
    split <;> simp_all
    rintro mem rfl
    contradiction
  | succ h ih =>
    rw [visit]
    split
    · simp only [List.mem_flatMap, lane_mem, ih]
      constructor
      · rintro ⟨j, lt, mem, eq⟩
        exact ⟨mem, by rw [group_next, eq]; omega⟩
      rintro ⟨mem, rfl⟩
      exact ⟨group h x % 64, Nat.mod_lt _ (by decide), mem, (parent ..).symm⟩
    next absent =>
      exact iff_of_false (by simp) (fun ⟨mem, eq⟩ => absent (occupied.mpr ⟨x,mem,eq⟩))

theorem visit_sorted (d : Side) (xs : List Nat) (h pos : Nat) :
    (visit d (marked xs) h pos).Pairwise (stronger d) := by
  induction h generalizing pos with
  | zero => rw [visit]; split <;> simp
  | succ h ih =>
    rw [visit]
    split
    · refine List.pairwise_flatMap.mpr ⟨fun _ _ => ih _, ?_⟩
      apply (lanes_ordered d).imp
      intro i j lt x hx y hy
      have gx := ((visit_mem ..).mp hx).2
      have gy := ((visit_mem ..).mp hy).2
      have xy := @monotone x y h
      have yx := @monotone y x h
      cases d <;> simp [stronger, ahead] at lt ⊢
      · have ne : ¬x ≤ y := fun e => by have := xy e; omega
        omega
      · have ne : ¬y ≤ x := fun e => by have := yx e; omega
        omega
    · simp

theorem visit_ok {d : Side} {xs : List Nat} {w : Nat} (fit : w ≤ sentinel)
    (bound : ∀ x ∈ xs, x < w) (sorted : xs.Pairwise (stronger d)) :
    visit d (marked xs) (depth w) 0 = xs := by
  refine ordered_ext ?_ (visit_sorted ..) sorted ?_
  · intro a b ab ba
    cases d <;> simp [stronger, ahead] at ab ba <;> omega
  · intro x
    rw [visit_mem]
    exact and_iff_left_of_imp (fun mem => top_group (bound _ mem) fit)

end Bitmap

theorem map_fetch {α β : Type} {get : β → Option α} {key : α → β} {xs : List α}
    (all : ∀ x ∈ xs, get (key x) = some x) : (xs.map key).mapM get = some xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have one := all a (by simp)
    have rest := ih (fun x hx => all _ (by simp [hx]))
    rw [List.map_cons, List.mapM_cons, one, rest]
    rfl

namespace Dense

def visit (p : Policy) (d : Side) (xs : Rows) : Option Rows :=
  (Bitmap.visit d (Bitmap.marked (bits p d xs)) (Bitmap.depth p.width) 0).mapM
    (fun i => Rows.find (p.start + i) xs)

theorem visit_ok {p : Policy} {w : Width} {xs : Rows} (h : OK p w xs)
    (fit : p.width ≤ sentinel) (d : Side) : visit p d xs = some (Rows.visit d xs) := by
  have strict : (bits p d xs).Pairwise (Bitmap.stronger d) := by
    apply List.pairwise_map.mpr
    apply (Rows.visit_strict h.sorted d).imp_of_mem
    intro a b ha hb ord
    have ka := (h.offset (Rows.visit_mem.mp ha)).1
    have kb := (h.offset (Rows.visit_mem.mp hb)).1
    cases d <;> simp [Bitmap.stronger, ahead] at * <;> omega
  rw [visit, Bitmap.visit_ok fit h.bounded strict]
  apply map_fetch (key := bit p)
  intro x mem
  have live := Rows.visit_mem.mp mem
  rw [(h.offset live).1]
  exact (Rows.find_key_iff h.sorted).mpr ⟨live, rfl⟩

end Dense
end Mazesoba.Storage
