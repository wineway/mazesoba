import Mazesoba.Storage.Create

/-! Concrete sparse-node budgets. The node address assignment is arbitrary.
For any high-water mark and free stack representing the current shape,
every prefix of a top-down allocation sequence succeeds. -/

namespace Mazesoba.Storage

variable {p : Policy} {w : Width} {x : Row} {k : Nat}

namespace Sparse

/-- First acquisition for a new root or both acquisitions for splitting
a full root, before any child descent or creation of a missing level. -/
def upfront (z : Sparse p w) : Nat :=
  if z.root.size = 0 then 1 else if z.root.shape.used = 2*p.kind.degree w then 2 else 0

theorem increase {z out : Sparse p w} (h : z.OK) (bound : x.key < 2^w.bits)
    (done : z.put x = some out) : z.root.nodes + z.upfront ≤ out.root.nodes := by
  obtain ⟨next, eq, valid, write, cost⟩ := put_ok h bound
  rw [done, Option.some.injEq] at eq
  subst next
  have live : x.key ∈ Rows.keys out.rows := by
    rw [write, Sparse.write]
    split
    · assumption
    · exact List.mem_map_of_mem ((Rows.insert_perm ..).mem_iff.mp List.mem_cons_self)
  have pos : out.root.size ≠ 0 := by
    rw [← valid.count]
    intro zero
    rw [List.eq_nil_of_length_eq_zero zero] at live; contradiction
  rw [upfront, Tree.Root.nodes, Tree.Root.nodes, if_neg pos]
  by_cases empty : z.root.size = 0
  · simp only [empty, if_true]; exact Tree.nodes_pos _
  rw [if_neg empty, if_neg empty]
  exact cost

theorem decrease {z out : Sparse p w} {endpoint : Option Side}
    (h : z.OK) (live : x ∈ z.rows) (top : ∀ d, endpoint = some d → Rows.top d z.rows = some x)
    (done : Index.prune z x.key endpoint = some out) : out.root.nodes ≤ z.root.nodes := by
  obtain ⟨next, eq, _, _, cost⟩ := Index.prune_ok h live top
  rw [done, Option.some.injEq] at eq
  subst next
  have pos : z.root.size ≠ 0 := by rw [← h.count]; exact Nat.ne_of_gt (List.length_pos_of_mem live)
  rw [Tree.Root.nodes, Tree.Root.nodes, if_neg pos]
  split
  · exact Nat.zero_le _
  exact cost

end Sparse

namespace Index

variable {z out : Index p w}

def nodes (z : Index p w) := Arena.used z.trees

def upfront (z : Index p w) (key : Nat) :=
  match p.zone key with
  | .low => z.low.upfront
  | .dense => 0
  | .high => z.high.upfront

theorem node_sum (z : Index p w) :
    z.nodes = (if p.hybrid then z.low.root.nodes else 0) + z.high.root.nodes := by
  unfold nodes trees Arena.used
  split <;> simp_all

theorem increase (h : z.OK) (bound : x.key < 2^w.bits) (done : z.put x = some out) :
    z.nodes + z.upfront x.key ≤ out.nodes := by
  rw [put] at done
  rw [node_sum, node_sum, upfront]
  cases zone : p.zone x.key with
  | low =>
    have hybrid : p.hybrid = true := by
      cases he : p.hybrid <;> simp_all [Policy.zone]
    rw [zone] at done
    obtain ⟨l, moved, rfl⟩ := Option.map_eq_some.mp done
    have := Sparse.increase h.low bound moved
    simp only [hybrid, if_true]
    omega
  | high =>
    rw [zone] at done
    obtain ⟨u, moved, rfl⟩ := Option.map_eq_some.mp done
    have := Sparse.increase h.high bound moved
    dsimp only
    omega
  | dense =>
    rw [zone] at done
    cases done
    exact Nat.le_refl _

theorem decrease {endpoint : Option Side} (h : z.OK) (live : x ∈ z.rows)
    (top : ∀ d, endpoint = some d → Rows.top d z.rows = some x)
    (done : z.remove x endpoint = some out) : out.nodes ≤ z.nodes := by
  have mem := h.routed live
  have endKey := fun d he => h.routed_top (top d he)
  rw [node_sum, node_sum]
  rw [remove] at done
  cases zone : p.zone x.key with
  | low =>
    rw [zone] at done mem endKey
    obtain ⟨l, moved, rfl⟩ := Option.map_eq_some.mp done
    have := Sparse.decrease h.low mem endKey moved
    dsimp only
    split <;> omega
  | high =>
    rw [zone] at done mem endKey
    obtain ⟨u, moved, rfl⟩ := Option.map_eq_some.mp done
    have := Sparse.decrease h.high mem endKey moved
    dsimp only
    omega
  | dense =>
    rw [zone] at done
    cases done
    exact Nat.le_refl _

theorem paired (a b : Index p w) : Arena.used (a.trees ++ b.trees) = a.nodes + b.nodes := by
  cases h : p.hybrid <;> simp [nodes, trees, Arena.used, h, Nat.add_assoc]

end Index
end Mazesoba.Storage
