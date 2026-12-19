import Mazesoba.Storage.LeafGrowth

/-! Internal rotations and joins keep descendant leaves in place. At the
leaf level, a merge retains the left name and removes its right neighbor. -/

namespace Mazesoba.Storage.Tree

variable {d s h i a b : Nat} {t u : Shape} {cs ls rs : List Shape}

theorem internal_balance {left right : List Shape}
    (done : balance d (.branch left) (.branch right) = some cs) :
    fringe cs = fringe left ++ fringe right := by
  simp only [balance, Shape.join] at done
  split at done
  · cases done; simp
  · cases done
    simp only [fringe_cons, fringe_nil, List.append_nil, Shape.cut, branch_sizes,
      fringe_cut, fringe_append]

theorem leaf_balance {x y : Nat} (enough : 2 ≤ b) (lost : x+y+1 = a+b)
    (done : balance d (.leaf x) (.leaf y) = some cs) :
    LeafEdit (fringe cs) [a,b] := by
  simp only [balance, Shape.join] at done
  split at done
  · cases done
    simpa using LeafEdit.split [] [] (x+y) a b (by omega)
  · cases done; exact .keep (by simp [Shape.cut])

private theorem repair_left (hd : 2 ≤ d) {l : Shape} (left : Child d h l)
    (old : Child d h t) (step : shrink d s h t i = some u)
    (edit : LeafEdit u.leaves t.leaves) (done : balance d l u = some cs) :
    LeafEdit (fringe cs) (l.leaves ++ t.leaves) := by
  cases h with
  | zero =>
    cases l with
    | branch _ => have := left.1; simp [Aligned] at this
    | leaf a =>
      cases t with
      | branch _ => contradiction
      | leaf b =>
        rw [shrink] at step
        split at step
        · cases step
          have bound : d ≤ b := old.2.1
          simpa using leaf_balance (a := a) (b := b) (by omega) (by omega) done
        · contradiction
  | succ k =>
    cases l with
    | leaf _ => have := left.1; simp [Aligned] at this
    | branch ls =>
      cases u with
      | leaf _ => simp [balance, Shape.join] at done
      | branch us =>
        rw [internal_balance done, ← branch_sizes, ← branch_sizes]
        simpa using edit.around (Shape.branch ls).leaves []

private theorem repair_right (hd : 2 ≤ d) {r : Shape} (right : Child d h r)
    (step : shrink d s h t i = some u)
    (edit : LeafEdit u.leaves t.leaves) (done : balance d u r = some cs) :
    LeafEdit (fringe cs) (t.leaves ++ r.leaves) := by
  cases h with
  | zero =>
    cases r with
    | branch _ => have := right.1; simp [Aligned] at this
    | leaf b =>
      cases t with
      | branch _ => contradiction
      | leaf a =>
        rw [shrink] at step
        split at step
        · cases step
          have bound : d ≤ b := right.2.1
          simpa using leaf_balance (a := a) (b := b) (by omega) (by omega) done
        · contradiction
  | succ k =>
    cases r with
    | leaf _ => have := right.1; simp [Aligned] at this
    | branch rs =>
      cases u with
      | leaf _ => simp [balance, Shape.join] at done
      | branch us =>
        rw [internal_balance done, ← branch_sizes, ← branch_sizes]
        simpa using edit.around [] (Shape.branch rs).leaves

theorem repair_leaves (hd : 2 ≤ d) (valid : ∀ x ∈ ls ++ t :: rs, Child d h x)
    (step : shrink d s h t i = some u) (edit : LeafEdit u.leaves t.leaves)
    (done : repair d ls u rs = some cs) :
    LeafEdit (fringe cs) (fringe (ls ++ t :: rs)) := by
  rw [repair.eq_def] at done
  split at done
  · cases done
    simpa using edit.around (fringe ls) (fringe rs)
  cases rev : ls.reverse with
  | nil =>
    have := List.reverse_eq_nil_iff.mp rev
    subst ls
    cases rs with
    | nil => contradiction
    | cons r rs =>
      obtain ⟨fixed, eq, rfl⟩ := Option.map_eq_some.mp done
      have sub := repair_right hd (valid r (by simp)) step edit eq
      simpa using sub.around [] (fringe rs)
  | cons l prev =>
    rw [rev] at done
    have eq : ls = prev.reverse ++ [l] := by
      simpa using congrArg List.reverse rev
    rw [eq] at valid ⊢
    obtain ⟨fixed, he, rfl⟩ := Option.map_eq_some.mp done
    have sub := repair_left hd (valid l (by simp)) (valid t (by simp)) step edit he
    simpa using sub.around (fringe prev.reverse) (fringe rs)

theorem shrink_leaves (hd : 2 ≤ d) (ok : Aligned d h t)
    (done : shrink d s h t i = some u) : LeafEdit u.leaves t.leaves := by
  induction h generalizing t u i with
  | zero =>
    cases t with
    | branch _ => contradiction
    | leaf _ =>
      rw [shrink] at done
      split at done
      · cases done; exact .keep (by simp)
      · contradiction
  | succ h ih =>
    cases t with
    | leaf _ => contradiction
    | branch cs =>
      have valid := branch_iff.mp ok
      by_cases len : 0 < cs.length
      · obtain ⟨f, eq, path⟩ := route_ok i len
        rw [shrink, eq] at done
        dsimp only at done
        cases sub : shrink d s h f.mid (childRank s f) with
        | none => rw [sub] at done; contradiction
        | some child =>
          rw [sub] at done
          obtain ⟨parts, repairEq, rfl⟩ := Option.map_eq_some.mp done
          have edited := ih (valid _ path.member).1 sub
          rw [← path.source, Focus.parts] at valid ⊢
          simpa only [branch_sizes] using repair_leaves hd valid sub edited repairEq
      · rw [List.eq_nil_of_length_eq_zero (show cs.length = 0 by omega)] at done
        contradiction

namespace Root

theorem contract_leaves (d s h : Nat) (t : Shape) :
    (contract (d := d) (s := s) h t).shape.leaves = t.leaves := by
  cases h with
  | zero => rfl
  | succ k =>
    cases t with
    | leaf _ => rfl
    | branch cs =>
      cases cs with
      | nil => rfl
      | cons c cs => cases cs <;> simp [contract]

theorem remove_leaves {z y : Root d s} (hd : 2 ≤ d) (ok : z.OK)
    (done : z.remove i = some y) : LeafEdit y.shape.leaves z.shape.leaves := by
  obtain ⟨u, step, rfl⟩ := Option.map_eq_some.mp done
  rw [contract_leaves]
  exact shrink_leaves hd ok.aligned step

end Root
end Mazesoba.Storage.Tree
