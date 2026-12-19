import Mazesoba.Storage.Shrink

/-! Track exactly where a leaf can appear. Interleaved B-tree separators
belong to their parent so an internal split preserves the entire leaf list. -/

namespace Mazesoba.Storage.Tree

def Shape.leaves : Shape → List Nat
  | .leaf n => [n]
  | .branch cs => (cs.map leaves).flatten

abbrev fringe (cs : List Shape) := (cs.map Shape.leaves).flatten

@[simp] theorem leaf_sizes (n : Nat) : (Shape.leaf n).leaves = [n] := Shape.leaves.eq_1 ..
@[simp] theorem branch_sizes (cs : List Shape) :
    (Shape.branch cs).leaves = fringe cs := Shape.leaves.eq_2 ..
@[simp] theorem fringe_cons (x : Shape) (xs : List Shape) :
    fringe (x::xs) = x.leaves ++ fringe xs := by simp [fringe]
@[simp] theorem fringe_nil : fringe [] = [] := rfl
@[simp] theorem fringe_append (a b : List Shape) :
    fringe (a ++ b) = fringe a ++ fringe b := by simp [fringe]

/-- The same leaf identities survive or a single adjacent pair replaces
one leaf. The first changed size pins down the precise split location. -/
inductive LeafEdit : List Nat → List Nat → Prop where
  | keep {xs ys} (same : xs.length = ys.length) : LeafEdit xs ys
  | split (pre post : List Nat) (a b c : Nat) (changed : a ≠ b) :
      LeafEdit (pre ++ a :: post) (pre ++ b :: c :: post)

variable {d h s i : Nat} {t u : Shape} {xs ys : List Nat} {cs : List Shape} {hit : Bool}

theorem LeafEdit.around (edit : LeafEdit xs ys) (l r : List Nat) :
    LeafEdit (l ++ xs ++ r) (l ++ ys ++ r) := by
  cases edit with
  | keep same => exact .keep (by simp [same])
  | split pre post a b c changed =>
    simpa using LeafEdit.split (l ++ pre) (post ++ r) a b c changed

theorem fringe_cut (cs : List Shape) (i : Nat) :
    fringe (cs.take i) ++ fringe (cs.drop i) = fringe cs := by
  rw [← fringe_append, List.take_append_drop]

theorem fringe_expand (cs : List Shape) (d : Nat) :
    fringe (expand d (.branch cs)) = fringe cs := by
  unfold expand
  split <;> simp [Shape.cut, fringe_cut]

private theorem push_full_leaf (hd : 2 ≤ d)
    (done : push d s hit (grow d s hit h) (.leaf (2*d)) i = some cs) :
    LeafEdit [(2*d)] (fringe cs) := by
  have sub : 2*d - d = d := by omega
  have leaf (n : Nat) : LeafEdit [2*d] [d,n] :=
    .split [] [] _ _ _ (by omega)
  have leaf' : LeafEdit [2*d] [d + added hit,d] :=
    .split [] [] _ _ _ (by unfold added; split <;> omega)
  simp only [push, expand, Shape.used, ↓reduceIte, Shape.cut, sub, route, span_leaf,
    List.isEmpty_cons, Bool.false_eq_true, or_false, List.isEmpty_nil, or_true, Option.map_some]
    at done
  by_cases left : i < d
  all_goals
    simp only [left, ↓reduceIte, Option.map] at done
    split at done
    · cases done; simpa using leaf d
    · cases h with
      | succ h => contradiction
      | zero =>
        simp only [grow, if_pos (show d < 2*d by omega)] at done
        cases done
        first | simpa [Focus.plug] using leaf' | simpa [Focus.plug] using leaf (d + added hit)

private theorem push_leaves (hd : 2 ≤ d)
    (ih : ∀ {a b : Shape} {k}, grow d s hit h a k = some b → LeafEdit a.leaves b.leaves)
    (done : push d s hit (grow d s hit h) t i = some cs) :
    LeafEdit t.leaves (fringe cs) := by
  by_cases full : t.used = 2*d ∧ ∃ n, t = .leaf n
  · obtain ⟨eq, n, rfl⟩ := full
    change n = _ at eq
    subst n
    simpa using push_full_leaf hd done
  have stable : fringe (expand d t) = t.leaves := by
    cases t with
    | leaf n =>
      have neq : (Shape.leaf n).used ≠ 2*d := fun h => full ⟨h,n,rfl⟩
      simp [expand, neq]
    | branch cs => simpa using fringe_expand cs d
  have enough : 0 < (expand d t).length := by unfold expand; split <;> simp
  obtain ⟨f, eq, r⟩ := route_ok i enough
  rw [push, eq] at done
  dsimp only at done
  rw [← stable]
  split at done
  · cases done; exact .keep (by simp)
  · obtain ⟨u, rec, rfl⟩ := Option.map_eq_some.mp done
    rw [← r.source, Focus.parts, Focus.plug]
    simpa using (ih rec).around (fringe f.left) (fringe f.right)

theorem grow_leaves (hd : 2 ≤ d) (done : grow d s hit h t i = some u) :
    LeafEdit t.leaves u.leaves := by
  induction h generalizing t i u with
  | zero =>
    cases t with
    | branch cs => contradiction
    | leaf n =>
      rw [grow] at done
      split at done
      · cases done; exact .keep (by simp)
      · contradiction
  | succ h ih =>
    cases t with
    | leaf n => contradiction
    | branch cs =>
      by_cases len : 0 < cs.length
      · obtain ⟨f, eq, r⟩ := route_ok i len
        rw [grow, eq] at done
        dsimp only at done
        split at done
        · cases done; exact .keep (by simp)
        · obtain ⟨parts, splitEq, rfl⟩ := Option.map_eq_some.mp done
          have sub := push_leaves hd (fun h => ih h) splitEq
          rw [← r.source, Focus.parts, Focus.plug]
          simpa using sub.around (fringe f.left) (fringe f.right)
      · rw [List.eq_nil_of_length_eq_zero (show cs.length = 0 by omega)] at done; contradiction

namespace Root

variable {z y : Root d s}

private theorem put_full_leaf (hd : 2 ≤ d)
    (done : grow d s hit 1 (.branch (expand d (.leaf (2*d)))) i = some u) :
    LeafEdit [2*d] u.leaves := by
  have sub : 2*d - d = d := by omega
  have leaf (n : Nat) : LeafEdit [2*d] [d,n] :=
    .split [] [] _ _ _ (by omega)
  have leaf' : LeafEdit [2*d] [d + added hit,d] :=
    .split [] [] _ _ _ (by unfold added; split <;> omega)
  have sm : d < 2*d := by omega
  by_cases left : i < d
  all_goals
    simp only [grow, expand, Shape.used, ↓reduceIte, Shape.cut, sub, route, span_leaf,
      List.isEmpty_cons, Bool.false_eq_true, or_false, List.isEmpty_nil, or_true, left,
      Option.map, push, sm, Nat.ne_of_lt sm, Focus.plug, Focus.separator, List.cons_append,
      List.nil_append]
      at done
    split at done
    · cases done; simpa using leaf d
    next miss =>
      simp only [if_neg miss] at done
      cases done
      first | simpa using leaf' | simpa using leaf (d + added hit)

theorem put_leaves (hd : 2 ≤ d) (ok : z.OK) (done : z.put i hit = some y) :
    LeafEdit z.shape.leaves y.shape.leaves := by
  obtain ⟨u, putEq, rfl⟩ := Option.map_eq_some.mp done
  have direct := grow_leaves hd putEq
  rw [prepare] at putEq direct
  by_cases full : z.shape.used = 2*d
  · rw [if_pos full] at putEq direct
    cases h : z.shape with
    | branch cs =>
      rw [h] at direct
      simpa [fringe_expand] using direct
    | leaf n =>
      rw [h] at full putEq
      change n = 2*d at full
      subst n
      have height : z.height = 0 := by
        cases he : z.height with
        | zero => rfl
        | succ k => have bad := ok.aligned; simp [he, h, Aligned] at bad
      simp only [height] at putEq
      rw [leaf_sizes]
      exact put_full_leaf hd putEq
  · rwa [if_neg full] at direct

end Root
end Mazesoba.Storage.Tree
