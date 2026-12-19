import Mazesoba.Storage.Grow

/-! Bottom-up deletion. For a B-tree separator the affected leaf is
reached by following the right edge of the child to its left. -/

namespace Mazesoba.Storage.Tree

variable {d s h i : Nat} {u t : Shape} {ls rs cs : List Shape}

def repair (d : Nat) (ls : List Shape) (t : Shape) (rs : List Shape) : Option (List Shape) :=
  if d ≤ t.used then some (ls ++ t :: rs) else
    match ls.reverse, rs with
    | l :: prev, _ => (balance d l t).map fun out => prev.reverse ++ out ++ rs
    | [], r :: rest => (balance d t r).map fun out => out ++ rest
    | [], [] => none

structure Fixed (d h : Nat) (src dst : List Shape) : Prop where
  valid : ∀ x ∈ dst, Child d h x
  lower : src.length ≤ dst.length + 1
  upper : dst.length ≤ src.length
  payload : mass dst = mass src
  cost : count dst ≤ count src

theorem repair_ok (hd : 2 ≤ d) (enough : 0 < ls.length + rs.length)
    (left : ∀ x ∈ ls, Child d h x) (right : ∀ x ∈ rs, Child d h x)
    (ok : Aligned d h t) (lo : d ≤ t.used+1) (hi : t.used ≤ 2*d) :
    ∃ out, repair d ls t rs = some out ∧ Fixed d h (ls ++ t :: rs) out := by
  unfold repair
  split
  next good =>
    refine ⟨_, rfl, ?_, Nat.le_succ _, Nat.le_refl _, rfl, Nat.le_refl _⟩
    intro x hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with l | rfl | r
    · exact left x l
    · exact ⟨ok, good, hi⟩
    · exact right x r
  next deficit =>
    cases rev : ls.reverse with
    | nil =>
      have nil := List.reverse_eq_nil_iff.mp rev
      subst ls
      cases rs with
      | nil => simp at enough
      | cons r rest =>
        have rg := right r (by simp)
        obtain ⟨out, eq, b⟩ := balance_ok hd ok rg.1 (.inl ⟨by omega, rg.2⟩)
        have len := b.length
        have cost := b.released
        refine ⟨out ++ rest, by simp [eq], ?_, ?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.mp hx with m | m
          · exact b.valid _ m
          exact right x (by simp [m])
        all_goals simp only [List.nil_append, List.length_append, List.length_cons,
          mass_append, mass_cons, b.payload, count_append, count_cons] <;> omega
    | cons l prev =>
      have lsEq : ls = prev.reverse ++ [l] := by rw [← List.reverse_reverse ls, rev]; simp
      rw [lsEq] at left ⊢
      have lg := left l (by simp)
      obtain ⟨out, eq, b⟩ := balance_ok hd lg.1 ok (.inr ⟨by omega, lg.2⟩)
      have len := b.length
      have cost := b.released
      refine ⟨prev.reverse ++ out ++ rs, by simp [eq], ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_append] at hx
        rcases hx with (m | m) | m
        · exact left x (by simp [m])
        · exact b.valid _ m
        exact right x m
      all_goals simp only [List.length_append, List.length_cons, List.length_nil, mass_append,
        mass_cons, b.payload, mass_nil, count_append, count_cons, count_nil] <;> omega

/-- Replacement by the predecessor consumes the last actual key of
the left child. Ordinary leaf ranks are already below that bound. -/
def childRank (s : Nat) (f : Focus) := if f.separator s then f.offset - 1 else f.offset

theorem child_rank {f : Focus} (r : Routed i cs f) (pad : s ≤ 1)
    (big : 2 ≤ f.mid.span) (live : i+s < mass cs) : childRank s f + s < f.mid.span := by
  rw [childRank]
  split
  next internal => unfold Focus.separator at internal; omega
  next normal =>
    exact r.descend s 1 pad (by decide) live (fun he => normal he.1)

def shrink (d s : Nat) : Nat → Shape → Nat → Option Shape
  | 0, .leaf n, i => if i+s < n then some (.leaf (n-1)) else none
  | h+1, .branch cs, i =>
    match route i cs with
    | none => none
    | some f =>
      match shrink d s h f.mid (childRank s f) with
      | none => none
      | some newChild => (repair d f.left newChild f.right).map Shape.branch
  | _, _, _ => none

structure Shrunk (d h : Nat) (t u : Shape) : Prop where
  aligned : Aligned d h u
  lower : t.used ≤ u.used + 1
  upper : u.used ≤ t.used
  payload : u.span + 1 = t.span
  cost : u.nodes ≤ t.nodes

theorem shrink_ok (hd : 2 ≤ d) (pad : s ≤ 1) (valid : Aligned d h t)
    (nonempty : 0 < h → 2 ≤ t.used) (live : i + s < t.span) :
    ∃ u, shrink d s h t i = some u ∧ Shrunk d h t u := by
  induction h generalizing t i with
  | zero =>
    cases t with
    | branch _ => simp [Aligned] at valid
    | leaf k =>
      rw [span_leaf] at live
      refine ⟨.leaf (k-1), by simp [shrink, live], ?_⟩
      constructor <;> simp [Aligned, Shape.used] <;> omega
  | succ h ih =>
    cases t with
    | leaf _ => simp [Aligned] at valid
    | branch cs =>
      have old := branch_iff.mp valid
      rw [span_branch] at live
      have two : 2 ≤ cs.length := nonempty (Nat.succ_pos h)
      obtain ⟨f, chosen, r⟩ := route_ok i (cs := cs) (by omega)
      have mid := old f.mid r.member
      have pass := child_rank r pad (Nat.le_trans hd (mid.span_lower hd)) live
      obtain ⟨u, step, g⟩ := ih mid.1 (fun _ => Nat.le_trans hd mid.2.1) pass
      have len := r.length
      have orig := r.mass
      have cost := r.count
      rw [← r.source, Focus.parts] at old
      obtain ⟨out, done, b⟩ := repair_ok (ls := f.left) (rs := f.right) hd (by omega)
        (fun x hx => old x (by simp [hx])) (fun x hx => old x (by simp [hx]))
        g.aligned (Nat.le_trans mid.2.1 g.lower) (Nat.le_trans g.upper mid.2.2)
      refine ⟨.branch out, by simp [shrink, chosen, step, done], branch_iff.mpr b.valid,
        ?_, ?_, ?_, ?_⟩
      all_goals
        have := g.payload
        have := g.cost
        obtain ⟨_, low, high, payload, total⟩ := b
        simp only [List.length_append, List.length_cons, Shape.used, span_branch, mass_append,
          mass_cons, nodes_branch, count_append, count_cons] at low high payload total ⊢
        omega

namespace Root

def contract : Nat → Shape → Root d s
  | h+1, .branch [child] => ⟨h, child⟩
  | h, tree => ⟨h, tree⟩

def remove (z : Root d s) (i : Nat) : Option (Root d s) :=
  (shrink d s z.height z.shape i).map (contract z.height)

theorem contract_ok (hd : 2 ≤ d) (pad : s ≤ 1) (ok : Aligned d h t)
    (low : s ≤ t.used) (nonempty : 0 < h → 1 ≤ t.used) (hi : t.used ≤ 2*d) :
    let out : Root d s := contract h t
    out.OK ∧ out.shape.span = t.span ∧ out.shape.nodes ≤ t.nodes := by
  cases h with
  | zero => exact ⟨⟨ok, low, by simp [contract], hi⟩, rfl, Nat.le_refl _⟩
  | succ h =>
    cases t with
    | leaf _ => simp [Aligned] at ok
    | branch cs =>
      cases cs with
      | nil => exact False.elim (Nat.not_succ_le_zero _ (nonempty (Nat.succ_pos _)))
      | cons x rest =>
        cases rest with
        | nil =>
          obtain ⟨aligned, l, r⟩ := branch_iff.mp ok x (by simp)
          refine ⟨⟨aligned, ?_, ?_, r⟩, ?_, ?_⟩
          all_goals simp [contract] <;> omega
        | cons y rest =>
          exact ⟨⟨ok, low, fun _ => Nat.le_add_left _ _, hi⟩, rfl, Nat.le_refl _⟩

theorem remove_ok {z : Root d s} (hd : 2 ≤ d) (pad : s ≤ 1) (h : z.OK)
    (live : i < z.size) : ∃ z', z.remove i = some z' ∧ z'.OK ∧ z'.size + 1 = z.size ∧
      z'.shape.nodes ≤ z.shape.nodes := by
  unfold size at live
  obtain ⟨u, eq, g⟩ := shrink_ok (i := i) hd pad h.aligned h.minBranch (by omega)
  have one : 0 < z.height → 1 ≤ u.used := by
    intro positive
    have := h.minBranch positive
    have := g.lower
    omega
  have low : s ≤ u.used := by
    by_cases pos : 0 < z.height
    · exact Nat.le_trans pad (one pos)
    have valid := g.aligned
    have count := g.payload
    rw [Nat.eq_zero_of_not_pos pos] at valid
    cases u <;> simp [Aligned, Shape.used] at valid count ⊢
    omega
  obtain ⟨ok, total, cost⟩ := contract_ok hd pad g.aligned low one (Nat.le_trans g.upper h.max)
  refine ⟨contract z.height u, by rw [remove, eq]; rfl, ok, ?_, Nat.le_trans cost g.cost⟩
  rw [size, size, total]
  have := g.payload
  omega

end Root
end Mazesoba.Storage.Tree
