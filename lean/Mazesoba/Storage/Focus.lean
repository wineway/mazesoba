import Mazesoba.Storage.Shape

/-! Rank descent in the in-order tape. A rank at the end of an overflowing
B+ maximum is clamped to the final child. An internal B-tree hit is
handled before splitting that child. -/

namespace Mazesoba.Storage.Tree

structure Focus where
  left : List Shape
  mid : Shape
  right : List Shape
  offset : Nat
  deriving Repr

def Focus.plug (f : Focus) (parts : List Shape) := f.left ++ parts ++ f.right

def Focus.parts (f : Focus) := f.left ++ f.mid :: f.right

def route (i : Nat) : List Shape → Option Focus
  | [] => none
  | c :: cs =>
    if i < c.span ∨ cs.isEmpty then some ⟨[], c, cs, i⟩
    else (route (i - c.span) cs).map (fun f => {f with left := c :: f.left})

structure Routed (i : Nat) (cs : List Shape) (f : Focus) : Prop where
  source : f.parts = cs
  position : mass f.left + f.offset = i
  bounded : f.offset < f.mid.span ∨ f.right = []

variable {i d h s : Nat} {cs parts : List Shape} {f : Focus}

theorem route_ok (i : Nat) (nonempty : 0 < cs.length) :
    ∃ f, route i cs = some f ∧ Routed i cs f := by
  induction cs generalizing i with
  | nil => simp at nonempty
  | cons c cs ih =>
    rw [route]
    split
    next first =>
      exact ⟨⟨[],c,cs,i⟩, rfl, rfl, Nat.zero_add _, by simpa using first⟩
    next later =>
      have lt : c.span ≤ i := Nat.le_of_not_gt (fun e => later (.inl e))
      obtain ⟨f, pick, r⟩ := ih (i - c.span) (by simp at later; exact List.length_pos_iff.mpr later.2)
      refine ⟨{f with left := c :: f.left}, by rw [pick]; rfl, ?_, ?_, r.bounded⟩
      · exact congrArg (List.cons c) r.source
      · change mass (c :: f.left) + f.offset = i
        rw [mass_cons, Nat.add_assoc, r.position, Nat.add_sub_of_le lt]

theorem Routed.member (r : Routed i cs f) : f.mid ∈ cs := by rw [← r.source]; simp [Focus.parts]

theorem Routed.bounds (r : Routed i cs f) (s : Nat) (small : s ≤ 1) (le : i + s ≤ mass cs) :
    f.offset + s ≤ f.mid.span := by
  have pos := r.position
  rw [← r.source, Focus.parts, mass_append, mass_cons] at le
  rcases r.bounded with lt | last
  · omega
  · rw [last, mass_nil] at le
    omega

theorem Routed.length (r : Routed i cs f) :
    cs.length = f.left.length + f.right.length + 1 := by
  rw [← r.source, Focus.parts, List.length_append, List.length_cons]; omega

theorem Routed.mass (r : Routed i cs f) :
    Tree.mass cs = Tree.mass f.left + f.mid.span + Tree.mass f.right := by
  rw [← r.source, Focus.parts, mass_append, mass_cons, Nat.add_assoc]

theorem Routed.count (r : Routed i cs f) :
    Tree.count cs = Tree.count f.left + f.mid.nodes + Tree.count f.right := by
  rw [← r.source, Focus.parts, count_append, count_cons, Nat.add_assoc]

theorem Routed.plug (r : Routed i cs f) (old : ∀ x ∈ cs, Child d h x)
    (new : ∀ x ∈ parts, Child d h x) : ∀ x ∈ f.plug parts, Child d h x := by
  rw [← r.source] at old
  intro x hx
  simp only [Focus.plug, List.mem_append] at hx
  rcases hx with (a | b) | c
  · exact old x (by simp [Focus.parts, a])
  · exact new x b
  · exact old x (by simp [Focus.parts, c])

def Focus.separator (f : Focus) (s : Nat) := s = 1 ∧ f.offset + 1 = f.mid.span
instance (f : Focus) (s : Nat) : Decidable (f.separator s) := by
  unfold Focus.separator
  infer_instance

/-- A gap may be at the end of the child. A key targeted for deletion
or a hit needs one more position unless it is the separator itself. -/
theorem Routed.descend (r : Routed i cs f) (s b : Nat) (pad : s ≤ 1) (extra : b ≤ 1)
    (le : i + s + b ≤ Tree.mass cs) (go : ¬ (f.separator s ∧ b = 1)) :
    f.offset + s + b ≤ f.mid.span := by
  have pos := r.position
  rw [r.mass] at le
  rcases r.bounded with lt | last
  · unfold Focus.separator at go
    omega
  · rw [last, mass_nil] at le
    omega

end Mazesoba.Storage.Tree
