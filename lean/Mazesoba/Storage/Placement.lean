import Mazesoba.Storage.Rep

/-! Give the local leaf names in every tree disjoint addresses in the
shared arena. The assignment works for every permutation of its live slots. -/

namespace Mazesoba.Storage

namespace Tree

private theorem fringe_bound {cs : List Shape}
    (children : ∀ t ∈ cs, t.leaves.length ≤ t.nodes) :
    (fringe cs).length ≤ count cs := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons t cs ih =>
    rw [fringe_cons, List.length_append, count_cons]
    exact Nat.add_le_add (children _ List.mem_cons_self) (ih (fun x hx => children x (by simp [hx])))

theorem leaves_bound {d h : Nat} {t : Shape} (valid : Aligned d h t) :
    t.leaves.length ≤ t.nodes := by
  induction h generalizing t with
  | zero => cases t <;> simp [Aligned] at valid ⊢
  | succ h ih =>
    cases t with
    | leaf _ => simp [Aligned] at valid
    | branch cs =>
      rw [branch_sizes, nodes_branch]
      exact Nat.le_succ_of_le (fringe_bound (fun x hx => ih (branch_iff.mp valid x hx).1))

theorem Root.leaf_bound {d s : Nat} {z : Root d s} (ok : z.OK) :
    z.leafCount ≤ z.nodes := by
  rw [leafCount, nodes]
  split
  · exact Nat.le_refl _
  · exact leaves_bound ok.aligned

end Tree

private theorem edge_member {xs : List Nat} {src : Option Nat} {to : Nat}
    (link : Chain.edge xs src = some to) : to ∈ xs := by
  cases src with
  | none => exact List.mem_of_mem_head? link
  | some i =>
    rw [Chain.edge] at link
    exact (List.dropWhile_sublist _).subset (List.mem_of_mem_tail (List.mem_of_mem_head? link))

theorem Fifo.OK.target {q : Fifo} {ids : List Nat} (ok : Fifo.OK q ids)
    (src : Option Nat) (active : Fifo.Source ids src) {to : Nat}
    (link : q.next.read src = some to ∨ q.prev.read src = some to) : to ∈ ids := by
  rw [ok.forward src active, ok.backward src active] at link
  exact link.elim edge_member (fun h => List.mem_reverse.mp (edge_member h))

namespace Arena

structure Placement (p : Policy) (w : Width) where
  tree : Sparse p w
  leaves : List (Nat × Nat)
  internal : List Nat

variable {p : Policy} {w : Width} {z : Sparse p w} {ts : List (Sparse p w)}
  {place : Placement p w}

def Placement.slots (a : Placement p w) := a.leaves.map Prod.snd ++ a.internal

structure Placement.OK (a : Placement p w) : Prop where
  valid : a.tree.OK
  count : a.slots.length = a.tree.root.nodes
  names : a.leaves.map Prod.fst = a.tree.chain.names

def assign (z : Sparse p w) (ids : List Nat) : Placement p w :=
  let n := z.chain.names.length
  ⟨z, z.chain.names.zip (ids.take n), ids.drop n⟩

variable {slots : List Nat}

theorem assign_ok (ok : z.OK) (len : slots.length = z.root.nodes) :
    (assign z slots).slots = slots ∧ (assign z slots).OK := by
  have bound : z.chain.names.length ≤ slots.length := by
    rw [len, ok.linked.count]
    exact Tree.Root.leaf_bound ok.root
  have size : (slots.take z.chain.names.length).length = z.chain.names.length := by
    rw [List.length_take, Nat.min_eq_left bound]
  have order : (assign z slots).slots = slots := by
    rw [Placement.slots, assign]
    dsimp only
    rw [List.map_snd_zip (Nat.le_of_eq size), List.take_append_drop]
  exact ⟨order, ok, by rw [order, len]; rfl, List.map_fst_zip (Nat.le_of_eq size.symm)⟩

def layout : List (Sparse p w) → List Nat → List (Placement p w)
  | [], _ => []
  | t :: rest, ids =>
    assign t (ids.take t.root.nodes) :: layout rest (ids.drop t.root.nodes)

theorem layout_ok (valid : ∀ t ∈ ts, t.OK) (size : slots.length = used ts) :
    (layout ts slots).map Placement.tree = ts ∧
    (layout ts slots).flatMap Placement.slots = slots ∧
    ∀ a ∈ layout ts slots, a.OK := by
  induction ts generalizing slots with
  | nil =>
    have nil := List.eq_nil_of_length_eq_zero size
    simp [layout, nil]
  | cons t ts ih =>
    change slots.length = t.root.nodes + used ts at size
    obtain ⟨head, ok⟩ := assign_ok (slots := slots.take t.root.nodes)
      (valid t List.mem_cons_self) (by rw [List.length_take]; omega)
    obtain ⟨trees, rest, more⟩ := ih (slots := slots.drop t.root.nodes)
      (fun x hx => valid x (by simp [hx])) (by rw [List.length_drop]; omega)
    rw [layout, List.map_cons, trees, List.flatMap_cons, head, rest, List.take_append_drop]
    exact ⟨rfl, rfl, fun a ha => (List.mem_cons.mp ha).elim (fun eq => eq.symm ▸ ok) (more _)⟩

def Placement.resolve (a : Placement p w) (id : Nat) :=
  (a.leaves.find? (fun x => x.1 == id)).map Prod.snd

theorem resolve_link (ok : place.OK) (src : Option Nat)
    (active : Fifo.Source place.tree.chain.names src) {id : Nat}
    (link : place.tree.chain.links.next.read src = some id ∨
      place.tree.chain.links.prev.read src = some id) :
    ∃ slot, place.resolve id = some slot ∧ slot ∈ place.slots := by
  have mem := ok.valid.linked.linked.target src active link
  rw [← ok.names] at mem
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
  have unique : (place.leaves.map Prod.fst).Nodup := ok.names.symm ▸ ok.valid.linked.unique
  exact ⟨x.2, by rw [Placement.resolve, find_key unique hx]; rfl,
    List.mem_append_left _ (List.mem_map_of_mem hx)⟩

end Arena

open Arena

theorem Rep.node_layout {p : Policy} {cfg : Config} {s : Book} {b : Impl p cfg.priceWidth}
    (r : Rep cfg b s) (slots : List Nat) (perm : slots.Perm b.arena.live) :
    let forest := layout b.trees slots
    forest.map Placement.tree = b.trees ∧ forest.flatMap Placement.slots = slots ∧
      slots.Nodup ∧ ∀ a ∈ forest, a.OK ∧
        ∀ slot ∈ a.slots, b.arena.pool.live slot ∧ slot < sentinel := by
  have valid : ∀ t ∈ b.trees, t.OK := by
    intro t ht
    have bid := (Index.arena (r.lane .buy).index).1
    have ask := (Index.arena (r.lane .sell).index).1
    exact (List.mem_append.mp ht).elim (bid t) (ask t)
  obtain ⟨trees, order, placed⟩ := layout_ok valid (perm.length_eq.trans r.arena.count)
  refine ⟨trees, order, perm.symm.nodup r.arena.slots.unique, ?_⟩
  intro a ha
  refine ⟨placed a ha, ?_⟩
  intro slot mem
  have live : slot ∈ b.arena.live := perm.mem_iff.mp (by
    rw [← order]
    exact List.mem_flatMap.mpr ⟨_, ha, mem⟩)
  have safe := State.address r.arena (addressable p _ r.cfgOK.2.2.2) live
  exact ⟨safe.1, safe.2.2⟩

end Mazesoba.Storage
