import Mazesoba.Storage.LeafLinks

namespace Mazesoba.Storage.Tree

variable {d s i : Nat} {z y : Root d s} {c : ChainState} {xs ys : List Nat}

namespace ChainState

def allocate (c : ChainState) (pos : Nat) := (fresh c.names).map (c.insert pos)

theorem allocate_ok {n : Nat} (ok : c.OK n) (pos : Nat) :
    ∃ out, c.allocate pos = some out ∧ out.OK (n+1) := by
  obtain ⟨x, eq, new, _⟩ := fresh_ok c.names
  exact ⟨_, by rw [allocate, eq]; rfl, insert_ok ok new pos⟩

def expand (c : ChainState) (before after : List Nat) :=
  if before.length = after.length then some c else
    c.allocate (common before after + 1)

def shrink (c : ChainState) (before after : List Nat) :=
  if after.length = before.length then some c else
    c.unlink (common after before + 1)

theorem expanded (edit : LeafEdit xs ys) (ok : c.OK xs.length) :
    ∃ out, c.expand xs ys = some out ∧ out.OK ys.length := by
  cases edit with
  | keep same => exact ⟨_, by rw [expand, if_pos same], same ▸ ok⟩
  | split l r a b k changed =>
    rw [expand, if_neg (by simp), common_first _ _ _ changed]
    have len : (l ++ b :: k :: r).length = (l ++ a :: r).length + 1 := by simp [Nat.add_assoc]
    rw [len]
    exact allocate_ok ok _

theorem shrunk (edit : LeafEdit xs ys) (ok : c.OK ys.length) :
    ∃ out, c.shrink ys xs = some out ∧ out.OK xs.length := by
  cases edit with
  | keep same => exact ⟨_, by rw [shrink, if_pos same], same.symm ▸ ok⟩
  | split l r a b k changed =>
    rw [shrink, if_neg (by simp), common_first _ _ _ changed]
    have len : (l ++ b :: k :: r).length = (l ++ a :: r).length + 1 := by simp [Nat.add_assoc]
    rw [len] at ok
    exact unlink_ok ok (by simp)

end ChainState

namespace Root

def leafCount (z : Root d s) := if z.size = 0 then 0 else z.shape.leaves.length

theorem single_leaf (hd : 3 ≤ d) (ok : z.OK) (one : z.size = 1) : z.leafCount = 1 := by
  have hd' : 2 ≤ d := by omega
  have charge := ok.charge hd'
  have low := Nat.mul_le_mul_right (z.nodes-1) (show 2 ≤ d-1 by omega)
  have number : z.nodes ≤ 1 := by omega
  rw [nodes, if_neg (by omega)] at number
  rw [leafCount, if_neg (by omega)]
  cases h : z.shape with
  | leaf n => simp
  | branch cs =>
    rw [h, nodes_branch] at number
    have len := ok.minBranch
    have height : 0 < z.height := by
      have valid := ok.aligned
      cases hh : z.height with
      | zero => simp [hh, h, Aligned] at valid
      | succ k => omega
    specialize len height
    rw [h] at len
    change 2 ≤ cs.length at len
    cases cs with
    | nil => contradiction
    | cons c cs =>
      rw [count_cons] at number
      have := nodes_pos c
      omega

def addLeaf (z y : Root d s) (links : ChainState) :=
  if z.size = 0 then links.allocate 0
  else links.expand z.shape.leaves y.shape.leaves

def dropLeaf (z y : Root d s) (links : ChainState) :=
  if y.size = 0 then links.unlink 0
  else links.shrink z.shape.leaves y.shape.leaves

theorem add_leaf {hit : Bool} (hd : 3 ≤ d) (ok : z.OK) (after : y.OK)
    (linked : c.OK z.leafCount) (done : z.put i hit = some y)
    (size : y.size = z.size + added hit) (live : 0 < y.size) :
    ∃ out, z.addLeaf y c = some out ∧ out.OK y.leafCount := by
  rw [addLeaf]
  split
  next empty =>
    rw [leafCount, if_pos empty] at linked
    have one : y.size = 1 := by unfold added at size; split at size <;> omega
    rw [single_leaf hd after one]
    exact ChainState.allocate_ok linked _
  next occupied =>
    rw [leafCount, if_neg occupied] at linked
    rw [leafCount, if_neg (by omega)]
    exact ChainState.expanded (put_leaves (by omega) ok done) linked

theorem drop_leaf (hd : 3 ≤ d) (ok : z.OK) (linked : c.OK z.leafCount)
    (done : z.remove i = some y) (size : y.size + 1 = z.size) :
    ∃ out, z.dropLeaf y c = some out ∧ out.OK y.leafCount := by
  rw [dropLeaf]
  split
  next empty =>
    rw [single_leaf hd ok (by omega)] at linked
    rw [leafCount, if_pos empty]
    exact ChainState.unlink_ok linked (by omega)
  next occupied =>
    rw [leafCount, if_neg (by omega)] at linked
    rw [leafCount, if_neg occupied]
    exact ChainState.shrunk (remove_leaves (by omega) ok done) linked

end Root
end Mazesoba.Storage.Tree
