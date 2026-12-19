import Mazesoba.Storage.Rows

/-! Per-node column edits under the effective shift policy. Inactive
lanes may contain arbitrary data. Endpoint erasure forces a plain move. -/

namespace Mazesoba.Storage.Node

variable {cap first last i : Nat} {xs : Rows}

def moved (p : Policy) (w : Width) (endpoint right : Bool) (cap first last : Nat)
    (a : Nat → Row) (j : Nat) : Row :=
  if p.masked && !endpoint && w == .w64 then
    ⟨shift right cap 8 first last (Row.key ∘ a) j, shift right cap 16 first last (Row.slot ∘ a) j⟩
  else if p.split && w == .w128 then
    let hi := copy right first last (high ∘ Row.key ∘ a) j
    let lo := copy right first last (low ∘ Row.key ∘ a) j
    ⟨hi * 2^64 + lo, copy right first last (Row.slot ∘ a) j⟩
  else copy right first last a j

theorem moved_eq (p : Policy) (w : Width) (endpoint right : Bool) (a : Nat → Row)
    (lo : 2 ≤ cap) (ord : first ≤ last) (hi : last < cap) :
    moved p w endpoint right cap first last a = copy right first last a := by
  funext j
  unfold moved
  split
  · have paired := congrFun (paired_shift lo ord hi right (Row.key ∘ a) (Row.slot ∘ a)) j
    have eq := congrArg (fun x => Row.mk x.1 x.2) paired
    refine eq.trans ?_
    unfold copy
    split <;> split <;> rfl
  · split
    · have join := split_shift right first last (Row.key ∘ a) j
      dsimp only at join ⊢
      rw [join]
      unfold copy
      split <;> split <;> rfl
    · rfl

def array (xs : Rows) (stale : Nat → Row) (j : Nat) := xs[j]?.getD (stale j)

def insert (p : Policy) (w : Width) (cap i : Nat) (x : Row) (xs : Rows) (stale : Nat → Row) :=
  let moved := moved p w false true cap i xs.length (array xs stale)
  (List.range (xs.length + 1)).map (fun j => if j = i then x else moved j)

def erase (p : Policy) (w : Width) (endpoint : Bool) (cap i : Nat) (xs : Rows)
    (stale : Nat → Row) :=
  let moved := moved p w endpoint false cap i (xs.length-1) (array xs stale)
  (List.range (xs.length-1)).map moved

private theorem inserted (x : Row) (le : i ≤ xs.length) :
    xs.insertIdx i x = Rows.addAt i x xs := by
  induction xs generalizing i with
  | nil => simp at le; subst i; rfl
  | cons a rest ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.insertIdx_succ_cons, ih (Nat.le_of_succ_le_succ le)]
      rfl

theorem insert_ok (p : Policy) (w : Width) (x : Row) (stale : Nat → Row)
    (lo : 2 ≤ cap) (ord : i ≤ xs.length) (room : xs.length < cap) :
    insert p w cap i x xs stale = Rows.addAt i x xs := by
  rw [← inserted x ord]
  simp only [insert, moved_eq p w false true _ lo ord room]
  apply List.ext_getElem (by simp [List.length_insertIdx_of_le_length ord])
  intro j hj hj'
  rw [List.getElem_map, List.getElem_range, List.getElem_insertIdx hj']
  simp only [copy, if_true]
  split
  next eq => subst j; simp
  next ne =>
    rw [List.length_insertIdx_of_le_length ord] at hj'
    split
    next later =>
      rw [dif_neg (by omega : ¬ j < i), array,
        List.getElem?_eq_getElem (by omega)]; rfl
    next early =>
      rw [dif_pos (by omega : j < i), array,
        List.getElem?_eq_getElem (by omega)]; rfl

theorem erase_ok (p : Policy) (w : Width) (endpoint : Bool) (stale : Nat → Row)
    (lo : 2 ≤ cap) (live : i < xs.length) (room : xs.length ≤ cap) :
    erase p w endpoint cap i xs stale = xs.eraseIdx i := by
  have ord : i ≤ xs.length-1 := by omega
  have hi : xs.length-1 < cap := by omega
  simp only [erase, moved_eq p w endpoint false _ lo ord hi]
  apply List.ext_getElem (by simp [List.length_eraseIdx, live])
  intro j hj hj'
  rw [List.getElem_map, List.getElem_range, List.getElem_eraseIdx hj']
  rw [List.length_eraseIdx, if_pos live] at hj'
  simp only [copy, Bool.false_eq_true, if_false]
  split
  next hit =>
    rw [dif_neg (by omega : ¬ j < i), array, List.getElem?_eq_getElem (by omega)]; rfl
  next miss =>
    rw [dif_pos (by omega : j < i), array, List.getElem?_eq_getElem (by omega)]; rfl

end Mazesoba.Storage.Node
