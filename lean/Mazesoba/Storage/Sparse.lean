import Mazesoba.Storage.LeafRead
import Mazesoba.Storage.Edit

namespace Mazesoba.Storage

/-- Arbitrary balanced shape plus its lossless in-order payload. Every
physical node has an interval on the tape. Splitting and joining change
the interval boundaries without moving a key away from its slot. -/
structure Sparse (p : Policy) (w : Width) where
  root : Tree.Root (p.kind.degree w) p.kind.sep
  rows : Rows
  chain : Tree.ChainState
  deriving Repr

namespace Sparse

variable {p : Policy} {w : Width} {z : Sparse p w} {x : Row} {q i : Nat}

structure OK (z : Sparse p w) : Prop where
  root : z.root.OK
  count : z.rows.length = z.root.size
  sorted : Rows.Strict z.rows
  keys : Rows.Bounded w z.rows
  linked : z.chain.OK z.root.leafCount

theorem degree (p : Policy) (w : Width) : 2 ≤ p.kind.degree w :=
  Nat.le_trans (by decide) (p.kind.geometry w).2.1

theorem pad (p : Policy) : p.kind.sep ≤ 1 := (p.kind.geometry .w64).2.2.2

def blank (p : Policy) (w : Width) : Sparse p w := ⟨.blank _ _, [], {}⟩

theorem blank_ok (p : Policy) (w : Width) : (blank p w).OK :=
  ⟨Tree.Root.blank_ok (degree p w) (pad p),
    by simp [blank, Tree.Root.blank, Tree.Root.size], .nil, by simp [blank, Rows.Bounded], by
      simpa [blank, Tree.Root.blank, Tree.Root.leafCount, Tree.Root.size] using Tree.ChainState.blank⟩

def lower (z : Sparse p w) (q : Nat) : Option Nat :=
  Tree.locate p w (p.kind.degree w) p.kind.sep q (fun _ => 0)
    z.root.height z.root.shape (Rows.keys z.rows)

def find (z : Sparse p w) (q : Nat) : Option (Option Row) :=
  (z.lower q).map fun i => Rows.exactAt q i z.rows

def visit (z : Sparse p w) (side : Side) : Option Rows := z.root.visit z.chain z.rows side

theorem lower_ok (h : z.OK) (bound : q < 2^w.bits) :
    z.lower q = some (Rows.index q z.rows) := by
  have length := h.count
  unfold Tree.Root.size at length
  have enough := h.root.enough (degree p w)
  exact Tree.locate_rank (degree p w) (pad p) h.root.aligned h.root.minBranch h.root.max
    (by rw [Rows.keys, List.length_map]; omega) h.sorted h.keys.keys bound p _

theorem find_ok (h : z.OK) (bound : q < 2^w.bits) :
    z.find q = some (Rows.find q z.rows) := by
  simp [find, lower_ok h bound, Rows.exactAt_find h.sorted]

theorem visit_ok (h : z.OK) (side : Side) :
    z.visit side = some (Rows.visit side z.rows) :=
  Tree.Root.visit_ok (degree p w) (pad p) h.root h.linked h.count side

def best (z : Sparse p w) (side : Side) : Option (Option Row) :=
  z.root.best z.chain z.rows side

theorem best_ok (h : z.OK) (side : Side) : z.best side = some (Rows.top side z.rows) :=
  Tree.Root.best_ok (degree p w) (pad p) h.root h.linked h.count side

def capacity (p : Policy) (w : Width) := 2*p.kind.degree w - p.kind.sep

theorem capacity_range (p : Policy) (w : Width) :
    2 ≤ capacity p w ∧ capacity p w < 64 := by
  obtain ⟨_, lo, hi, pad⟩ := p.kind.geometry w
  unfold capacity
  omega

/-- A single leaf executes the column edit directly. For a deeper tree
the in-order tape uses the equation proved for every local node edit. -/
def addRow (z : Sparse p w) (i : Nat) (x : Row) :=
  if z.root.height = 0 ∧ z.rows.length < capacity p w then
    Node.insert p w (capacity p w) i x z.rows (fun _ => ⟨0, 0⟩)
  else Rows.addAt i x z.rows

def dropRow (z : Sparse p w) (i : Nat) (endpoint : Bool) :=
  if z.root.height = 0 ∧ z.rows.length ≤ capacity p w then
    Node.erase p w endpoint (capacity p w) i z.rows (fun _ => ⟨0, 0⟩)
  else z.rows.eraseIdx i

theorem add_row (le : i ≤ z.rows.length) (x : Row) : z.addRow i x = Rows.addAt i x z.rows := by
  rw [addRow]
  split
  next h => exact Node.insert_ok _ _ _ _ (capacity_range ..).1 le h.2
  · rfl

theorem drop_row (live : i < z.rows.length) (endpoint : Bool) :
    z.dropRow i endpoint = z.rows.eraseIdx i := by
  rw [dropRow]
  split
  next h => exact Node.erase_ok _ _ _ _ (capacity_range ..).1 live h.2
  · rfl

/-- A hit keeps the stored row. Only a miss invokes the level allocator
in the caller, which supplies the missing row's slot. -/
def put (z : Sparse p w) (x : Row) : Option (Sparse p w) :=
  match z.lower x.key with
  | none => none
  | some i =>
    let hit := (Rows.exactAt x.key i z.rows).isSome
    (z.root.put i hit).bind fun root =>
      (z.root.addLeaf root z.chain).map fun chain =>
        ⟨root, (if hit then z.rows else z.addRow i x), chain⟩

def write (x : Row) (xs : Rows) :=
  if x.key ∈ Rows.keys xs then xs else Rows.insert x xs

theorem put_ok (h : z.OK) (bound : x.key < 2^w.bits) :
    ∃ out, z.put x = some out ∧ out.OK ∧ out.rows = write x z.rows ∧
      z.root.shape.nodes + (if z.root.shape.used = 2*p.kind.degree w then 2 else 0) ≤
        out.root.shape.nodes := by
  simp only [put, lower_ok h bound, Rows.exactAt_find h.sorted]
  have length := h.count
  cases found : Rows.find x.key z.rows with
  | none =>
    have miss := Rows.find_miss.mp found
    have le := Rows.index_le x.key z.rows
    obtain ⟨u, eq, ok, size, cost⟩ := Tree.Root.put_ok (degree p w) (pad p)
      h.root false (i := Rows.index x.key z.rows) (by simpa [← length])
    have perm := Rows.insert_perm x z.rows
    obtain ⟨chain, add, linked⟩ := Tree.Root.add_leaf (p.kind.geometry w).2.1 h.root ok
      h.linked eq size (by simp [size, Tree.added])
    refine ⟨⟨u, Rows.insert x z.rows, chain⟩, ?_,
      ⟨ok, ?_, Rows.insert_strict h.sorted miss, ?_, linked⟩,
      by simp [write, miss], cost⟩
    · simp [eq, add, Rows.insert, add_row le]
    · rw [← perm.length_eq, List.length_cons, length, size]; rfl
    · intro a ha
      rcases List.mem_cons.mp (perm.mem_iff.mpr ha) with rfl | mem
      · exact bound
      exact h.keys _ mem
  | some row =>
    have ⟨mem, same⟩ := (Rows.find_key_iff h.sorted).mp found
    have hit : x.key ∈ Rows.keys z.rows := List.mem_map.mpr ⟨_, mem, same⟩
    have atKey := Rows.index_hit h.sorted mem
    rw [same] at atKey
    obtain ⟨live, _⟩ := List.getElem?_eq_some_iff.mp atKey
    obtain ⟨u, eq, ok, size, cost⟩ := Tree.Root.put_ok (degree p w) (pad p)
      h.root true (i := Rows.index x.key z.rows) (by rw [← length]; exact live)
    obtain ⟨chain, add, linked⟩ := Tree.Root.add_leaf (p.kind.geometry w).2.1 h.root ok
      h.linked eq size (by rw [size, ← length]; omega)
    exact ⟨⟨u, z.rows, chain⟩, by simp [eq, add], ⟨ok, by simpa [size, Tree.added] using length,
      h.sorted, h.keys, linked⟩, by simp [write, hit], cost⟩

def removeAt (z : Sparse p w) (i : Nat) (endpoint : Bool) :=
  (z.root.remove i).bind fun root =>
    (z.root.dropLeaf root z.chain).map fun chain =>
      Sparse.mk (p := p) (w := w) root (z.dropRow i endpoint) chain

def erase (z : Sparse p w) (key : Nat) : Option (Sparse p w) :=
  (z.lower key).bind (fun i => if (Rows.exactAt key i z.rows).isSome then z.removeAt i false else none)

def pop (z : Sparse p w) (side : Side) :=
  z.removeAt (if side = .buy then z.rows.length-1 else 0) true

theorem remove_ok {endpoint : Bool} (h : z.OK) (live : z.rows[i]? = some x) :
    ∃ out, z.removeAt i endpoint = some out ∧ out.OK ∧ out.rows = Rows.erase x.key z.rows ∧
      out.root.shape.nodes ≤ z.root.shape.nodes := by
  have lt := (List.getElem?_eq_some_iff.mp live).choose
  obtain ⟨u, eq, good, len, cost⟩ :=
    Tree.Root.remove_ok (degree p w) (pad p) h.root (i := i) (by rwa [← h.count])
  have sub := List.eraseIdx_sublist z.rows i
  obtain ⟨chain, drop, linked⟩ := Tree.Root.drop_leaf (p.kind.geometry w).2.1 h.root
    h.linked eq len
  refine ⟨⟨u, z.rows.eraseIdx i, chain⟩, by simp [removeAt, eq, drop, drop_row lt], ⟨good, ?_,
    List.Pairwise.sublist (sub.map _) h.sorted, fun a ha => h.keys a (sub.subset ha), linked⟩,
    Rows.erase_at h.sorted live, cost⟩
  change (z.rows.eraseIdx i).length = u.size
  rw [List.length_eraseIdx, if_pos lt, h.count, ← len, Nat.add_sub_cancel]

theorem erase_ok (h : z.OK) (live : x ∈ z.rows) :
    ∃ out, z.erase x.key = some out ∧ out.OK ∧ out.rows = Rows.erase x.key z.rows ∧
      out.root.shape.nodes ≤ z.root.shape.nodes := by
  have found := (Rows.find_key_iff h.sorted).mpr ⟨live, rfl⟩
  simp only [erase, lower_ok h (h.keys x live)]
  have someHit : (Rows.exactAt x.key (Rows.index x.key z.rows) z.rows).isSome = true := by
    rw [Rows.exactAt_find h.sorted, found]; rfl
  change ∃ out, (if (Rows.exactAt _ _ _).isSome then _ else _) = some out ∧ _
  rw [if_pos someHit]
  exact remove_ok h (Rows.index_hit h.sorted live)

theorem pop_ok {side : Side} (h : z.OK) (live : Rows.top side z.rows = some x) :
    ∃ out, z.pop side = some out ∧ out.OK ∧ out.rows = Rows.erase x.key z.rows ∧
      out.root.shape.nodes ≤ z.root.shape.nodes := remove_ok h (Rows.top_index live)

end Sparse
end Mazesoba.Storage
