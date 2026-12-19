import Mazesoba.Storage.Rebalance
import Mazesoba.Storage.Links

/-! B+ leaves carry the payload. An arbitrary injection of runs into
arena slots induces the links, cached endpoints and the order of reads. -/

namespace Mazesoba.Storage.Tree

abbrev Leaves := List (Nat × Rows)

def readLeaf (leaves : Leaves) (slot : Nat) :=
  leaves.find? (fun entry => entry.1 == slot)

def linkedWalk (leaves : Leaves) (d : Side) : Option Rows := do
  let ids := leaves.map Prod.fst
  let path := if d = .buy then ids.reverse else ids
  let slots ← Chain.follow path path.length (Chain.edge path none)
  let rows ← slots.mapM (readLeaf leaves)
  return (rows.map (fun entry => Rows.visit d entry.2)).flatten

theorem linked_walk {leaves : Leaves} (unique : (leaves.map Prod.fst).Nodup) (d : Side) :
    linkedWalk leaves d = some (Rows.visit d (leaves.map Prod.snd).flatten) := by
  have get : ∀ x ∈ leaves, readLeaf leaves x.1 = some x := fun _ hx => find_key unique hx
  cases d with
  | sell =>
    have walk := Chain.walk unique
    have hits := map_fetch (key := Prod.fst) get
    simp only [linkedWalk, reduceCtorEq, if_false, walk]
    change (do
      let rows ← (leaves.map Prod.fst).mapM (readLeaf leaves)
      pure (rows.map (fun (e : Nat × Rows) => Rows.visit .sell e.2)).flatten) = _
    rw [hits]; rfl
  | buy =>
    have walk := Chain.walk ((List.reverse_perm _).symm.nodup unique)
    have hits := map_fetch (xs := leaves.reverse) (key := Prod.fst)
      (get := readLeaf leaves) (fun x hx => get x (List.mem_reverse.mp hx))
    rw [List.map_reverse] at hits
    simp only [linkedWalk, if_true, walk]
    change (do
      let rows ← (leaves.map Prod.fst).reverse.mapM (readLeaf leaves)
      pure (rows.map (fun (e : Nat × Rows) => Rows.visit .buy e.2)).flatten) = _
    rw [hits]
    simp [Rows.visit, List.map_reverse, List.reverse_flatten, Function.comp_def]

theorem linked_slots {slots : List Nat} {parts : List Rows}
    (unique : slots.Nodup) (len : slots.length = parts.length) (d : Side) :
    linkedWalk (slots.zip parts) d = some (Rows.visit d parts.flatten) := by
  rw [linked_walk (by rw [List.map_fst_zip (Nat.le_of_eq len)]; exact unique),
    List.map_snd_zip (Nat.le_of_eq len.symm)]

/-- Splitting keeps the old slot as the left leaf. The new right leaf
becomes the last leaf precisely when the suffix is empty. -/
theorem leaf_split (l r : List Nat) (old fresh : Nat) (unique : (l ++ old :: r).Nodup)
    (free : fresh ∉ l ++ old :: r) :
    let after := l ++ old :: fresh :: r
    after.Nodup ∧ after.head? = (l ++ old :: r).head? ∧
      after.getLast? = (if r.isEmpty then some fresh else r.getLast?) ∧
      ∀ src, Chain.edge after src =
        (if src = some fresh then r.head?
        else if src = some old then some fresh else Chain.edge (l ++ old :: r) src) ∧
        Chain.edge after.reverse src =
        (if src = some fresh then some old
        else if src = r.head? then some fresh else Chain.edge (l ++ old :: r).reverse src) := by
  have ok : ((l ++ [old]) ++ fresh :: r).Nodup :=
    List.perm_middle.symm.nodup (List.nodup_cons.mpr ⟨by simpa using free, by simpa using unique⟩)
  refine ⟨by simpa using ok, by simp [List.head?_append], ?_, ?_⟩
  · cases r with
    | nil => simp
    | cons a as' =>
      cases h : (a::as').getLast? with
      | none => simp at h
      | some b => simp [h]
  · intro src
    exact ⟨by simpa using Chain.splice ok src, by simpa using Chain.splice_back ok src⟩

theorem leaf_merge (l r : List Nat) (left right : Nat)
    (unique : (l ++ left :: right :: r).Nodup) :
    let before := l ++ left :: right :: r
    let after := l ++ left :: r
    after.Nodup ∧ after.head? = before.head? ∧
      after.getLast? = (if r.isEmpty then some left else r.getLast?) ∧
      ∀ src, src ≠ some right →
        Chain.edge after src = (if src = some left then r.head? else Chain.edge before src) ∧
        Chain.edge after.reverse src =
          (if src = r.head? then some left else Chain.edge before.reverse src) := by
  have ok : ((l ++ [left]) ++ right :: r).Nodup := by simpa
  have eq : ((l ++ [left]) ++ right :: r).erase right = l ++ left :: r := by
    rw [List.erase_append_right _ (Chain.prior_fresh ok), List.erase_cons_head]; simp
  refine ⟨by rw [← eq]; exact ok.sublist List.erase_sublist, by simp [List.head?_append], ?_, ?_⟩
  · cases r with
    | nil => simp
    | cons a as' =>
      cases h : (a::as').getLast? with
      | none => simp at h
      | some b => simp [h]
  · intro src live
    have links := Chain.unlink ok src live
    dsimp only at links
    rw [eq] at links
    simpa using links

variable {d s : Nat} {z : Root d s} {xs : Rows}

def indexWalk (z : Root d s) (xs : Rows) (side : Side) : Option Rows :=
  if xs.isEmpty then some [] else if s = 0 then
    (chunks (plan s z.height z.shape) xs).bind fun parts =>
      linkedWalk ((List.range parts.length).zip parts) side
  else walk z xs side

theorem index_walk (hd : 2 ≤ d) (pad : s ≤ 1) (h : z.OK)
    (len : xs.length = z.size) (side : Side) :
    indexWalk z xs side = some (Rows.visit side xs) := by
  rw [indexWalk]
  split
  next nil => simp [Rows.visit, List.isEmpty_iff.mp nil]
  split
  next bplus =>
    subst s
    have w := plan_size hd pad h.aligned h.minLeaf h.minBranch
    unfold Root.size at len
    obtain ⟨parts, eq, flat, _⟩ := chunks_ok (xs := xs) (rs := plan 0 z.height z.shape) (by omega)
    rw [eq]
    exact (linked_slots List.nodup_range List.length_range side).trans (by rw [flat])
  · exact walk_ok hd pad h len side

end Mazesoba.Storage.Tree
