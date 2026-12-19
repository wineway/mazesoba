import Mazesoba.Storage.LeafState
import Mazesoba.Storage.Extrema

/-! Read the first and last leaf through the maintained cache. The B+
visitor follows stored links. A B-tree interleaves separators in a visit
and skips them when assigning leaf addresses. -/

namespace Mazesoba.Storage.Tree

variable {d s h n : Nat} {z : Root d s} {t : Shape} {cs : List Shape}
  {xs : Rows} {rs : List Run} {parts : List Rows} {c : ChainState}

def Run.isLeaf : Run → Bool
  | .leaf _ => true
  | .separator => false

private theorem weave_count (s : Nat) (sub : Shape → List Run)
    (each : ∀ child ∈ cs, ((sub child).filter Run.isLeaf).length = child.leaves.length) :
    ((weave s sub cs).filter Run.isLeaf).length = (fringe cs).length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have rec := ih (fun x hx => each x (by simp [hx]))
    have here := each c (by simp)
    rw [weave]
    cases cs <;> simp [bridge, Run.isLeaf, rec, here]

theorem plan_leaves (valid : Aligned d h t) (s : Nat) :
    ((plan s h t).filter Run.isLeaf).length = t.leaves.length := by
  induction h generalizing t with
  | zero => cases t <;> simp [Aligned, plan, Run.isLeaf] at valid ⊢
  | succ h ih =>
    cases t with
    | leaf _ => simp [Aligned] at valid
    | branch cs =>
      rw [plan, branch_sizes]
      exact weave_count _ _ (fun x hx => ih (branch_iff.mp valid x hx).1)

/-- Associate only actual leaves with entries in the leaf chain. -/
def blocks (runs : List Run) (payload : List Rows) : List Rows :=
  ((runs.zip payload).filter fun p => p.1.isLeaf).map Prod.snd

theorem blocks_length (len : parts.length = rs.length) :
    (blocks rs parts).length = (rs.filter Run.isLeaf).length := by
  induction rs generalizing parts with
  | nil => simp [blocks]
  | cons r rs ih =>
    cases parts with
    | nil => contradiction
    | cons a parts =>
      have eq := ih (parts := parts) (by simpa using len)
      cases r <;> simp [blocks, Run.isLeaf] at eq ⊢ <;> exact eq

theorem blocks_ends (ends : Ends rs) (len : parts.length = rs.length) :
    (blocks rs parts).head? = parts.head? ∧ (blocks rs parts).getLast? = parts.getLast? := by
  constructor
  · obtain ⟨_, he, _⟩ := ends.first
    obtain ⟨rs, rfl⟩ := List.head?_eq_some_iff.mp he
    cases parts with
    | nil => contradiction
    | cons _ _ => simp [blocks, Run.isLeaf]
  · obtain ⟨_, he, _⟩ := ends.last
    obtain ⟨rs, rfl⟩ := List.getLast?_eq_some_iff.mp he
    cases h : parts.getLast? with
    | none => simp [List.getLast?_eq_none_iff.mp h] at len
    | some last =>
      obtain ⟨front, rfl⟩ := List.getLast?_eq_some_iff.mp h
      rw [blocks, List.zip_append (show rs.length = front.length by
        simp only [List.length_append, List.length_singleton] at len; omega)]
      simp [Run.isLeaf]

namespace ChainState

def endpoint (c : ChainState) (parts : List Rows) (side : Side) : Option Rows := do
  let id ← if side = .buy then c.links.prev.start else c.links.next.start
  let entry ← readLeaf (c.names.zip parts) id
  return entry.2

theorem endpoint_ok (valid : c.OK n) (len : parts.length = n) (side : Side) :
    c.endpoint parts side = if side = .buy then parts.getLast? else parts.head? := by
  let table := c.names.zip parts
  have names : table.map Prod.fst = c.names := List.map_fst_zip (by simp [valid.count, len])
  have values : table.map Prod.snd = parts := List.map_snd_zip (by simp [valid.count, len])
  have get : ∀ x ∈ table, readLeaf table x.1 = some x :=
    fun _ mem => find_key (by rw [names]; exact valid.unique) mem
  rw [endpoint, valid.linked.tail, valid.linked.head]
  change (show Option Rows from do
    let id ← if side = Side.buy then c.names.getLast? else c.names.head?
    let entry ← readLeaf table id
    return entry.2) = _
  rw [← names, ← values, List.head?_map, List.getLast?_map, List.head?_map, List.getLast?_map]
  cases side with
  | sell =>
    cases he : table.head? with
    | none => rfl
    | some a => simp [get _ (List.mem_of_mem_head? he)]
  | buy =>
    cases he : table.getLast? with
    | none => rfl
    | some a => simp [get _ (List.mem_of_getLast? he)]

def visit (c : ChainState) (parts : List Rows) (side : Side) : Option Rows := do
  let ids ← if side = .buy then
      c.links.prev.walk c.names.reverse c.names.length c.links.prev.start
    else c.links.next.walk c.names c.names.length c.links.next.start
  let entries ← ids.mapM (readLeaf (c.names.zip parts))
  return (entries.map fun e => Rows.visit side e.2).flatten

theorem visit_ok (valid : c.OK n) (len : parts.length = n) (side : Side) :
    c.visit parts side = some (Rows.visit side parts.flatten) := by
  have same := valid.count.trans len.symm
  rw [← linked_slots valid.unique same]
  have links := Fifo.traverse valid.linked valid.unique
  simp only [visit, linkedWalk, List.map_fst_zip (Nat.le_of_eq same), links.1, links.2]
  cases side
  · simp only [if_true, Chain.walk ((List.reverse_perm _).symm.nodup valid.unique)]
  · simp only [reduceCtorEq, if_false, Chain.walk valid.unique]

end ChainState
namespace Root

def best (z : Root d s) (chain : ChainState) (xs : Rows) (side : Side) : Option (Option Row) :=
  if z.size = 0 then some none else do
    let rs := plan s z.height z.shape
    let parts ← chunks rs xs
    let leaf ← chain.endpoint (blocks rs parts) side
    let row ← Rows.top side leaf
    return some row

theorem best_ok (hd : 2 ≤ d) (pad : s ≤ 1) (ok : z.OK)
    (linked : c.OK z.leafCount) (len : xs.length = z.size) (side : Side) :
    z.best c xs side = some (Rows.top side xs) := by
  rw [← extreme_ok hd pad ok len side, best, extreme]
  split
  · rfl
  next live =>
    rw [leafCount, if_neg live] at linked
    have width := plan_size hd pad ok.aligned ok.minLeaf ok.minBranch
    unfold size at len live
    have ends := plan_ends hd pad ok.aligned (show s < z.shape.span by omega) ok.minBranch
    obtain ⟨parts, eq, _, sizes⟩ := chunks_ok (xs := xs) (rs := plan s z.height z.shape) (by omega)
    have count := congrArg List.length sizes
    simp only [List.length_map] at count
    have edges := blocks_ends ends count
    dsimp only
    rw [eq]
    simp only [Option.bind_eq_bind, Option.some_bind,
      ChainState.endpoint_ok linked ((blocks_length count).trans (plan_leaves ok.aligned s)),
      edges.1, edges.2]
    split <;> rfl

def visit (z : Root d s) (chain : ChainState) (xs : Rows) (side : Side) : Option Rows :=
  if z.size = 0 then some [] else if s = 0 then
    (chunks (plan s z.height z.shape) xs).bind fun parts => chain.visit parts side
  else walk z xs side

theorem visit_ok (hd : 2 ≤ d) (pad : s ≤ 1) (ok : z.OK)
    (linked : c.OK z.leafCount) (len : xs.length = z.size) (side : Side) :
    z.visit c xs side = some (Rows.visit side xs) := by
  rw [visit]
  split
  next empty => simp [Rows.visit, List.eq_nil_of_length_eq_zero (len.trans empty)]
  next live =>
    split
    next bplus =>
      subst s
      rw [leafCount, if_neg live] at linked
      have width := plan_size hd pad ok.aligned ok.minLeaf ok.minBranch
      unfold size at len
      obtain ⟨parts, eq, flat, sizes⟩ := chunks_ok (xs := xs) (rs := plan 0 z.height z.shape)
        (by omega)
      have all : (plan 0 z.height z.shape).filter Run.isLeaf = plan 0 z.height z.shape := by
        apply List.filter_eq_self.mpr
        intro run mem
        cases run with
        | leaf _ => rfl
        | separator => exact False.elim (leaf_only _ _ mem)
      have total := plan_leaves ok.aligned 0
      rw [all] at total
      have count := congrArg List.length sizes
      simp only [List.length_map] at count
      rw [eq, Option.some_bind, ChainState.visit_ok linked (count.trans total),
        flat]
    · exact walk_ok hd pad ok len side

end Root
end Mazesoba.Storage.Tree
