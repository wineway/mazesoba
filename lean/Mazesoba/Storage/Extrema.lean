import Mazesoba.Storage.Leaf

/-! Both sparse tree kinds cache the first and last leaf. Even when
internal nodes hold real B-tree entries, neither endpoint is internal. -/

namespace Mazesoba.Storage.Tree

variable {d s : Nat} {z : Root d s} {xs : Rows} {rs : List Run} {parts : List Rows}

theorem first_part (ends : Ends rs) (sizes : parts.map List.length = rs.map Run.len) :
    ∃ x tail, parts.head? = some (x :: tail) ∧ parts.flatten.head? = some x := by
  obtain ⟨n, head, pos⟩ := ends.first
  have h := congrArg List.head? sizes
  rw [List.head?_map, List.head?_map, head] at h
  cases parts with
  | nil => contradiction
  | cons a rest =>
    cases a with
    | nil => simp [Run.len] at h; omega
    | cons x tail => exact ⟨x, tail, rfl, rfl⟩

theorem last_part (ends : Ends rs) (sizes : parts.map List.length = rs.map Run.len) :
    ∃ x init, parts.getLast? = some (init ++ [x]) ∧ parts.flatten.getLast? = some x := by
  obtain ⟨n, last, pos⟩ := ends.last
  have h := congrArg List.getLast? sizes
  rw [List.getLast?_map, List.getLast?_map, last] at h
  cases he : parts.getLast? with
  | none => rw [he] at h; contradiction
  | some part =>
    have le : part.length = n := by simpa [he, Run.len] using h
    obtain ⟨prev, eq⟩ := List.getLast?_eq_some_iff.mp he
    cases e : part.getLast? with
    | none => simp [List.getLast?_eq_none_iff.mp e] at le; omega
    | some x =>
      obtain ⟨init, rfl⟩ := List.getLast?_eq_some_iff.mp e
      exact ⟨x, init, rfl, by simp [eq]⟩

def extreme (z : Root d s) (xs : Rows) (side : Side) : Option (Option Row) :=
  if z.size = 0 then some none else do
    let parts ← chunks (plan s z.height z.shape) xs
    let leaf ← if side = .buy then parts.getLast? else parts.head?
    let row ← Rows.top side leaf
    return some row

theorem extreme_ok (hd : 2 ≤ d) (pad : s ≤ 1) (h : z.OK)
    (len : xs.length = z.size) (side : Side) :
    extreme z xs side = some (Rows.top side xs) := by
  rw [extreme]
  split
  next empty =>
    have nil := List.eq_nil_of_length_eq_zero (len.trans empty)
    rw [nil]; cases side <;> rfl
  next nonempty =>
    have w := plan_size hd pad h.aligned h.minLeaf h.minBranch
    unfold Root.size at len nonempty
    have ends := plan_ends hd pad h.aligned (show s < z.shape.span by omega) h.minBranch
    obtain ⟨parts, eq, flat, sizes⟩ := chunks_ok (xs := xs) (rs := plan s z.height z.shape) (by omega)
    rw [eq, ← flat]
    cases side with
    | sell =>
      obtain ⟨x, tail, first, top⟩ := first_part ends sizes
      simp [Rows.top, first, top]
    | buy =>
      obtain ⟨x, rest, last, top⟩ := last_part ends sizes
      simp [Rows.top, last, top]

end Mazesoba.Storage.Tree
