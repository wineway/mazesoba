import Mazesoba.Storage.Common

/-! A shape is an ordered tree. Its payload tape is in visit order.
Augment the used count by one in a B-tree so each child span includes
its right separator, except for the terminal gap at the very end. -/

namespace Mazesoba.Storage

def Kind.sep : Kind → Nat
  | .bplus => 0
  | .btree => 1

def Kind.minimum (k : Kind) (w : Width) : Nat :=
  match k, w with
  | .bplus, .w64 => 20
  | .bplus, .w128 => 18
  | .btree, _ => 15

def Kind.degree (k : Kind) (w : Width) := k.minimum w + k.sep

theorem Kind.geometry (k : Kind) (w : Width) :
    let bytes := if w = .w64 then 512 else 768
    let key := w.bits / 8
    let m := if k = .bplus then ((bytes-16)/(key+4))/2
      else (((bytes-key-4)/(key+8))-1)/2
    k.minimum w = m ∧ 3 ≤ k.degree w ∧ 2 * k.degree w < 64 ∧ k.sep ≤ 1 := by
  cases k <;> cases w <;> decide

namespace Tree

inductive Shape where
  | leaf (count : Nat)
  | branch (children : List Shape)
  deriving Repr

namespace Shape
def used : Shape → Nat
  | .leaf c => c
  | .branch cs => cs.length

def span : Shape → Nat
  | .leaf c => c
  | .branch cs => (cs.map span).sum

def nodes : Shape → Nat
  | .leaf _ => 1
  | .branch cs => (cs.map nodes).sum + 1

def cut (t : Shape) (atPos : Nat) : Shape × Shape :=
  match t with
  | .leaf n => (.leaf atPos, .leaf (n - atPos))
  | .branch cs => (.branch (cs.take atPos), .branch (cs.drop atPos))

def join : Shape → Shape → Option Shape
  | .leaf a, .leaf b => some (.leaf (a+b))
  | .branch a, .branch b => some (.branch (a++b))
  | _, _ => none

end Shape

abbrev mass (cs : List Shape) := (cs.map Shape.span).sum
abbrev count (cs : List Shape) := (cs.map Shape.nodes).sum

def Aligned (d : Nat) : Nat → Shape → Prop
  | 0, .leaf _ => True
  | h+1, .branch cs => ∀ t ∈ cs, Aligned d h t ∧ d ≤ t.used ∧ t.used ≤ 2*d
  | _, _ => False

def Child (d h : Nat) (t : Shape) := Aligned d h t ∧ d ≤ t.used ∧ t.used ≤ 2*d

variable {d h i : Nat} {t u : Shape} {cs : List Shape}

@[simp] theorem mass_cons (t : Shape) (cs : List Shape) :
    mass (t::cs) = t.span + mass cs := by simp [mass]
@[simp] theorem mass_nil : mass [] = 0 := rfl
@[simp] theorem mass_append (xs ys : List Shape) :
    mass (xs ++ ys) = mass xs + mass ys := by induction xs <;> simp_all [Nat.add_assoc]
@[simp] theorem count_cons (t : Shape) (cs : List Shape) :
    count (t::cs) = t.nodes + count cs := by simp [count]
@[simp] theorem count_nil : count [] = 0 := rfl
@[simp] theorem count_append (xs ys : List Shape) :
    count (xs ++ ys) = count xs + count ys := by induction xs <;> simp_all [Nat.add_assoc]

@[simp] theorem span_leaf (n : Nat) : (Shape.leaf n).span = n := Shape.span.eq_1 ..
@[simp] theorem span_branch (cs : List Shape) : (Shape.branch cs).span = mass cs :=
  Shape.span.eq_2 ..
@[simp] theorem nodes_leaf (n : Nat) : (Shape.leaf n).nodes = 1 := Shape.nodes.eq_1 ..
@[simp] theorem nodes_branch (cs : List Shape) : (Shape.branch cs).nodes = count cs + 1 :=
  Shape.nodes.eq_2 ..

theorem branch_iff : Aligned d (h+1) (.branch cs) ↔ ∀ t ∈ cs, Child d h t := by
  rw [Aligned]; rfl

theorem list_charge (d : Nat) (charging : ∀ t ∈ cs, (d-1)*t.nodes + 1 ≤ t.span) :
    (d-1)*count cs + cs.length ≤ mass cs := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have one := charging c (by simp)
    have rest := ih (fun x hx => charging x (by simp [hx]))
    rw [mass_cons, count_cons, Nat.mul_add, List.length_cons]
    omega

theorem Child.charge (hd : 2 ≤ d) (g : Child d h t) : (d-1)*t.nodes + 1 ≤ t.span := by
  induction h generalizing t with
  | zero =>
    cases t with
    | branch cs => have bad := g.1; simp [Aligned] at bad
    | leaf n =>
      have ge : d ≤ n := g.2.1
      simp only [nodes_leaf, span_leaf, Nat.mul_one]
      omega
  | succ h ih =>
    cases t with
    | leaf _ => have bad := g.1; simp [Aligned] at bad
    | branch cs =>
      have ge : d ≤ cs.length := g.2.1
      have children := branch_iff.mp g.1
      have lower := list_charge (cs := cs) d (fun c hc => ih (children c hc))
      simp only [nodes_branch, span_branch, Nat.mul_add, Nat.mul_one]
      omega

theorem Aligned.span_lower (hd : 2 ≤ d) (ok : Aligned d h t) : t.used ≤ t.span := by
  cases h <;> cases t <;> simp [Aligned, Shape.used] at ok ⊢
  next cs =>
    have h := list_charge (cs := cs) d (fun c hc => Child.charge hd (ok c hc))
    omega

theorem Child.span_lower (g : Child d h t) (hd : 2 ≤ d) : d ≤ t.span :=
  Nat.le_trans g.2.1 (g.1.span_lower hd)

theorem Aligned.root_charge (hd : 2 ≤ d) (ok : Aligned d h t)
    {s : Nat} (pad : s ≤ t.used) : (d-1)*(t.nodes - 1) ≤ t.span - s := by
  cases h <;> cases t <;> simp [Aligned, Shape.used] at ok pad ⊢
  next cs =>
    have h := list_charge (cs := cs) d (fun c hc => Child.charge hd (ok c hc))
    omega

theorem nodes_pos (t : Shape) : 0 < t.nodes := by cases t <;> simp

structure Division (d h i : Nat) (t a b : Shape) : Prop where
  left : Aligned d h a
  right : Aligned d h b
  usedLeft : a.used = i
  usedRight : b.used = t.used - i
  payload : a.span + b.span = t.span
  allocated : a.nodes + b.nodes = t.nodes + 1

theorem divide (ok : Aligned d h t) (le : i ≤ t.used) :
    Division d h i t (t.cut i).1 (t.cut i).2 := by
  cases h with
  | zero =>
    cases t with
    | branch cs => simp [Aligned] at ok
    | leaf n =>
      change i ≤ n at le
      constructor <;> simp [Shape.cut, Shape.used, Aligned, Nat.add_sub_of_le le]
  | succ h =>
    cases t with
    | leaf n => simp [Aligned] at ok
    | branch cs =>
      change i ≤ cs.length at le
      have all := branch_iff.mp ok
      have payload := mass_append (cs.take i) (cs.drop i)
      have nodes := count_append (cs.take i) (cs.drop i)
      rw [List.take_append_drop] at payload nodes
      simp only [Shape.cut]
      constructor
      · exact branch_iff.mpr (fun x hx => all x (List.mem_of_mem_take hx))
      · exact branch_iff.mpr (fun x hx => all x (List.mem_of_mem_drop hx))
      · simp [Shape.used, Nat.min_eq_left le]
      · simp [Shape.used]
      · simpa only [span_branch] using payload.symm
      · simp only [nodes_branch]; omega

theorem combine (a : Aligned d h t) (b : Aligned d h u) :
    ∃ v, t.join u = some v ∧ Aligned d h v ∧
      v.used = t.used + u.used ∧ v.span = t.span + u.span ∧ v.nodes + 1 = t.nodes + u.nodes := by
  cases h <;> cases t <;> cases u <;>
    simp [Aligned, Shape.join, Shape.used] at a b ⊢
  next =>
    refine ⟨?_, ?_⟩
    · intro x hx; exact hx.elim (a x) (b x)
    · omega

def expand (d : Nat) (t : Shape) : List Shape :=
  if t.used = 2*d then [(t.cut d).1, (t.cut d).2] else [t]

structure Expanded (d h : Nat) (t : Shape) (parts : List Shape) : Prop where
  ready : ∀ x ∈ parts, Child d h x ∧ x.used < 2*d
  length : parts.length = 1 ∨ parts.length = 2
  payload : mass parts = t.span
  allocated : count parts + 1 = t.nodes + parts.length

theorem expand_ok (hd : 2 ≤ d) (g : Child d h t) : Expanded d h t (expand d t) := by
  unfold expand
  split
  next full =>
    have v := divide g.1 (i := d) (by omega)
    refine ⟨?_, .inr rfl, by simpa using v.payload, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | tail
      · have le := v.usedLeft
        exact ⟨⟨v.left, by omega, by omega⟩, by omega⟩
      rw [List.mem_singleton.mp tail]
      have le := v.usedRight
      exact ⟨⟨v.right, by omega, by omega⟩, by omega⟩
    · simp only [count_cons, count_nil, List.length_cons, List.length_nil]
      have := v.allocated
      omega
  next notFull =>
    have lt := Nat.lt_of_le_of_ne g.2.2 notFull
    constructor <;> simp [g, lt]

/-- A deficit of one is repaired by retaining the left slot on a merge.
Otherwise the cut moves by one in the direction of the deficient child. -/
def balance (d : Nat) (a b : Shape) : Option (List Shape) :=
  match a.join b with
  | none => none
  | some both =>
    if both.used ≤ 2*d then some [both] else
      let atPos := if a.used < d then d else both.used - d
      some [(both.cut atPos).1, (both.cut atPos).2]

structure Repaired (d h : Nat) (a b : Shape) (out : List Shape) : Prop where
  valid : ∀ x ∈ out, Child d h x
  length : out.length = 1 ∨ out.length = 2
  payload : mass out = a.span + b.span
  released : count out + 2 = a.nodes + b.nodes + out.length

theorem balance_ok (hd : 2 ≤ d) (atree : Aligned d h t) (btree : Aligned d h u)
    (low : t.used + 1 = d ∧ d ≤ u.used ∧ u.used ≤ 2*d ∨
           u.used + 1 = d ∧ d ≤ t.used ∧ t.used ≤ 2*d) :
    ∃ out, balance d t u = some out ∧ Repaired d h t u out := by
  obtain ⟨v, joined, ok, used, spans, nodes⟩ := combine atree btree
  simp only [balance, joined]
  by_cases merge : v.used ≤ 2*d
  · rw [if_pos merge]
    refine ⟨[v], rfl, ?_, .inl rfl, by simpa using spans, ?_⟩
    · intro x hx
      rw [List.mem_singleton.mp hx]
      exact ⟨ok, by omega, merge⟩
    · simp only [count_cons, count_nil, List.length_singleton]
      omega
  · rw [if_neg merge]
    let k := if t.used < d then d else v.used - d
    have dl : d ≤ k ∧ k ≤ 2*d ∧ d ≤ v.used - k ∧ v.used - k ≤ 2*d := by
      unfold k
      split <;> omega
    have div := divide ok (i := k) (by omega)
    refine ⟨[(v.cut k).1, (v.cut k).2], rfl, ?_, .inr rfl, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | last
      · exact ⟨div.left, by rw [div.usedLeft]; exact dl.1, by rw [div.usedLeft]; exact dl.2.1⟩
      rw [List.mem_singleton.mp last]
      exact ⟨div.right, by rw [div.usedRight]; exact dl.2.2.1, by rw [div.usedRight]; exact dl.2.2.2⟩
    · simpa using div.payload.trans spans
    · simp only [count_cons, count_nil, List.length_cons, List.length_nil]
      have := div.allocated
      omega

end Tree
end Mazesoba.Storage
