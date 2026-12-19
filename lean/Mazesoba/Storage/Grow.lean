import Mazesoba.Storage.Focus

/-! Top-down insertion, including the second hit test after promotion.
Both full root and full child splits happen even for an existing leaf key. -/

namespace Mazesoba.Storage.Tree

def added (hit : Bool) := if hit then 0 else 1

def push (d s : Nat) (hit : Bool) (recurse : Shape → Nat → Option Shape)
    (t : Shape) (i : Nat) : Option (List Shape) :=
  let parts := expand d t
  match route i parts with
  | none => none
  | some f =>
    if f.separator s ∧ hit.toNat = 1 then some parts
    else (recurse f.mid f.offset).map fun fresh => f.plug [fresh]

def grow (d s : Nat) (hit : Bool) : Nat → Shape → Nat → Option Shape
  | 0, .leaf n, _ =>
    if n < 2*d then some (.leaf (n + added hit)) else none
  | h+1, .branch cs, i =>
    match route i cs with
    | none => none
    | some f =>
      if f.separator s ∧ hit.toNat = 1 then some (.branch cs)
      else (push d s hit (grow d s hit h) f.mid f.offset).map fun parts => .branch (f.plug parts)
  | _, _, _ => none

structure Grown (d h : Nat) (hit : Bool) (t u : Shape) : Prop where
  aligned : Aligned d h u
  lower : t.used ≤ u.used
  upper : u.used ≤ t.used+1
  payload : u.span = t.span + added hit
  monotone : t.nodes ≤ u.nodes

def Grows (d h s : Nat) (hit : Bool) (fn : Shape → Nat → Option Shape) :=
  ∀ (t : Shape) (i : Nat), Aligned d h t → (0 < h → 0 < t.used) → t.used < 2*d → i + s + hit.toNat ≤ t.span →
    ∃ u, fn t i = some u ∧ Grown d h hit t u

variable {d h s i : Nat} {hit : Bool} {t : Shape} {fn : Shape → Nat → Option Shape}

theorem hit_bit (hit : Bool) : hit.toNat ≤ 1 := by cases hit <;> decide

theorem push_ok (hd : 2 ≤ d) (pad : s ≤ 1) (ih : Grows d h s hit fn)
    (valid : Child d h t) (le : i + s + hit.toNat ≤ t.span) :
    ∃ out, push d s hit fn t i = some out ∧ (∀ x ∈ out, Child d h x) ∧
      (out.length = 1 ∨ out.length = 2) ∧ mass out = t.span + added hit ∧ t.nodes ≤ count out := by
  have e := expand_ok hd valid
  have lengths := e.length
  have alloc := e.allocated
  have bigger : t.nodes ≤ count (expand d t) := by omega
  obtain ⟨f, chosen, r⟩ := route_ok i (cs := expand d t) (by omega)
  simp only [push, chosen]
  split
  next direct =>
    have present : hit = true := by cases hit <;> simp_all [Bool.toNat]
    exact ⟨_, rfl, fun x hx => (e.ready x hx).1, lengths, by simp [present, added, e.payload], bigger⟩
  next deeper =>
    obtain ⟨child, room⟩ := e.ready _ r.member
    have go := r.descend s hit.toNat pad (hit_bit hit) (by rw [e.payload]; exact le) deeper
    obtain ⟨u, update, ok⟩ := ih f.mid f.offset child.1 (fun _ => Nat.lt_of_lt_of_le (by omega) child.2.1) room go
    have full : Child d h u :=
      ⟨ok.aligned, Nat.le_trans child.2.1 ok.lower, Nat.le_trans ok.upper room⟩
    refine ⟨f.plug [u], by rw [update]; rfl, r.plug (fun x hx => (e.ready x hx).1)
      (fun x hx => by rwa [List.mem_singleton.mp hx]), ?_, ?_, ?_⟩
    · have := r.length
      simp only [Focus.plug, List.length_append, List.length_singleton]
      omega
    · have := e.payload
      rw [r.mass] at this
      simp only [Focus.plug, mass_append, mass_cons, mass_nil, ok.payload]
      omega
    · rw [r.count] at bigger
      simp only [Focus.plug, count_append, count_cons, count_nil]
      have := ok.monotone
      omega

theorem grow_ok (hd : 2 ≤ d) (pad : s ≤ 1) (hit : Bool) (h : Nat) :
    Grows d h s hit (grow d s hit h) := by
  induction h with
  | zero =>
    intro t i valid nonempty room le
    cases t with
    | branch _ => simp [Aligned] at valid
    | leaf n =>
      change n < 2*d at room
      refine ⟨.leaf (n + added hit), by rw [grow, if_pos room], ?_⟩
      cases hit <;> constructor <;> simp [Aligned, Shape.used, added]
  | succ h ih =>
    intro t i valid nonempty room le
    cases t with
    | leaf _ => simp [Aligned] at valid
    | branch cs =>
      change cs.length < 2*d at room
      rw [span_branch] at le
      by_cases enough : 0 < cs.length
      · obtain ⟨f, chosen, r⟩ := route_ok i enough
        simp only [grow, chosen]
        split
        next direct =>
          have present : hit = true := by cases hit <;> simp_all [Bool.toNat]
          refine ⟨_, rfl, valid, Nat.le_refl _, Nat.le_succ _, ?_, Nat.le_refl _⟩
          simp [added, present]
        next deeper =>
          have old := branch_iff.mp valid
          have go := r.descend s hit.toNat pad (hit_bit hit) le deeper
          obtain ⟨out, step, children, len, mass', cost⟩ := push_ok hd pad ih (old _ r.member) go
          refine ⟨.branch (f.plug out), by rw [step]; rfl,
            branch_iff.mpr (r.plug old children), ?_, ?_, ?_, ?_⟩
          · have l := r.length
            simp only [Shape.used, Focus.plug, List.length_append]
            omega
          · have l := r.length
            simp only [Shape.used, Focus.plug, List.length_append]
            omega
          · simp only [span_branch, Focus.plug, mass_append, mass', r.mass]
            omega
          · simp only [nodes_branch, Focus.plug, count_append, r.count]
            omega
      · exact False.elim (enough (nonempty (Nat.succ_pos _)))

structure Root (d s : Nat) where
  height : Nat
  shape : Shape
  deriving Repr

namespace Root

def blank (d s : Nat) : Root d s := ⟨0, .leaf s⟩

structure OK (z : Root d s) : Prop where
  aligned : Aligned d z.height z.shape
  minLeaf : s ≤ z.shape.used
  minBranch : 0 < z.height → 2 ≤ z.shape.used
  max : z.shape.used ≤ 2*d

def size (z : Root d s) := z.shape.span - s

def nodes (z : Root d s) := if z.size = 0 then 0 else z.shape.nodes

theorem blank_ok (hd : 2 ≤ d) (pad : s ≤ 1) : (blank d s).OK :=
  ⟨by simp [blank, Aligned], Nat.le_refl _, by simp [blank], by simp [blank, Shape.used]; omega⟩

theorem OK.enough {z : Root d s} (h : z.OK) (hd : 2 ≤ d) : s ≤ z.shape.span :=
  Nat.le_trans h.minLeaf (h.aligned.span_lower hd)

theorem OK.charge {z : Root d s} (h : z.OK) (hd : 2 ≤ d) :
    (d-1) * (z.nodes - 1) ≤ z.size := by
  unfold nodes
  split
  · simp
  exact h.aligned.root_charge hd h.minLeaf

def prepare (z : Root d s) : Root d s :=
  if z.shape.used = 2*d then ⟨z.height+1, .branch (expand d z.shape)⟩ else z

def put (z : Root d s) (i : Nat) (hit : Bool) : Option (Root d s) :=
  (grow d s hit z.prepare.height z.prepare.shape i).map (Root.mk z.prepare.height)

variable {z : Root d s}

theorem prepare_ok (hd : 2 ≤ d) (pad : s ≤ 1) (h : z.OK) :
    z.prepare.OK ∧ z.prepare.shape.used < 2*d ∧ z.prepare.shape.span = z.shape.span ∧
    z.prepare.shape.nodes = z.shape.nodes + if z.shape.used = 2*d then 2 else 0 := by
  unfold prepare
  split
  next full =>
    have e := expand_ok hd (show Child d z.height z.shape from ⟨h.aligned, by omega, h.max⟩)
    have len : (expand d z.shape).length = 2 := by simp [expand, full]
    have alloc := e.allocated
    refine ⟨⟨branch_iff.mpr (fun x hx => (e.ready x hx).1), ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    all_goals simp only [Shape.used, len, span_branch, e.payload, nodes_branch] <;> omega
  next space => exact ⟨h, Nat.lt_of_le_of_ne h.max space, rfl, rfl⟩

theorem put_ok (hd : 2 ≤ d) (pad : s ≤ 1) (h : z.OK) (hit : Bool)
    (le : i + hit.toNat ≤ z.size) :
    ∃ z', z.put i hit = some z' ∧ z'.OK ∧ z'.size = z.size + added hit ∧
      z.shape.nodes + (if z.shape.used = 2*d then 2 else 0) ≤ z'.shape.nodes := by
  obtain ⟨prepared, room, span, cost⟩ := prepare_ok hd pad h
  have nonempty : 0 < z.prepare.height → 0 < z.prepare.shape.used :=
    fun lt => Nat.lt_of_lt_of_le (by decide) (prepared.minBranch lt)
  have enough := h.enough hd
  unfold size at le
  obtain ⟨u, update, g⟩ := grow_ok hd pad hit _ _ i prepared.aligned nonempty room (by omega)
  refine ⟨⟨z.prepare.height, u⟩, by rw [put, update]; rfl,
    ⟨g.aligned, Nat.le_trans prepared.minLeaf g.lower,
      fun pos => Nat.le_trans (prepared.minBranch pos) g.lower, Nat.le_trans g.upper room⟩, ?_, ?_⟩
  · simp only [size, g.payload, span]
    omega
  · rw [← cost]
    exact g.monotone

end Root
end Mazesoba.Storage.Tree
