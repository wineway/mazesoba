import Mazesoba.Storage.Pop
import Mazesoba.Storage.Arena

namespace Mazesoba.Storage

inductive Zone where
  | low | dense | high
  deriving DecidableEq, Repr

/-- The lower guard precedes subtraction. No narrowed offset participates
in a range check, in particular for 128-bit prices. -/
def Policy.zone (p : Policy) (key : Nat) :=
  if !p.hybrid then Zone.high
  else if key < p.start then .low
  else if key-p.start < p.width then .dense else .high

def Within (p : Policy) (zone : Zone) (xs : Rows) :=
  ∀ x ∈ xs, p.zone x.key = zone

variable {p : Policy} {xs ys : Rows} {x y : Row} {q : Nat} {w : Width} {d : Side}

theorem dense_iff :
    p.zone q = .dense ↔ p.hybrid = true ∧ p.start ≤ q ∧ q - p.start < p.width := by
  unfold Policy.zone
  split <;> repeat' split
  all_goals simp_all <;> omega

theorem dense_safe (fit : p.width ≤ sentinel) (inRange : p.zone q = .dense) :
    p.start + (q - p.start) = q ∧ q - p.start < sentinel ∧
    (BitVec.ofNat 32 (q - p.start)).toNat = q - p.start := by
  obtain ⟨_, lo, hi⟩ := dense_iff.mp inRange
  rw [BitVec.toNat_ofNat]
  unfold sentinel at *
  exact ⟨by omega, by omega, Nat.mod_eq_of_lt (by omega)⟩

theorem dense_sub {k : Width} (fits : q < 2^k.bits) (inRange : p.zone q = .dense) :
    (BitVec.ofNat k.bits q - BitVec.ofNat k.bits p.start).toNat = q - p.start := by
  have le := (dense_iff.mp inRange).2.1
  have a : (BitVec.ofNat k.bits q).toNat = q := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have b : (BitVec.ofNat k.bits p.start).toNat = p.start := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt le fits)]
  rw [BitVec.toNat_sub_of_le (by rwa [BitVec.le_def, a, b]), a, b]

theorem low_first (small : p.zone x.key = .low) (other : p.zone y.key ≠ .low) :
    x.key < y.key := by
  unfold Policy.zone at small other
  split at small
  · contradiction
  next hybrid =>
    rw [if_neg hybrid] at other
    split at small <;> split at other <;> simp_all <;> split at * <;> simp_all <;> omega

theorem high_last (small : p.zone x.key = .dense) (other : p.zone y.key = .high) :
    x.key < y.key := by
  obtain ⟨hyb, lo, hi⟩ := dense_iff.mp small
  simp [Policy.zone, hyb] at other
  split at other <;> simp_all <;> omega

namespace Rows

theorem no_other {a b : Zone} (h : Within p a xs) (z : p.zone q = b) (ne : a ≠ b) :
    erase q xs = xs := by
  apply List.filter_eq_self.mpr
  intro x hx
  exact bne_iff_ne.mpr (fun eq => ne ((h x hx).symm.trans (eq ▸ z)))

@[simp] theorem erase_append (q : Nat) (xs ys : Rows) :
    erase q (xs ++ ys) = erase q xs ++ erase q ys := List.filter_append ..

theorem move_key {zone : Zone} (h : Within p zone xs) (key : q ∈ keys xs) : p.zone q = zone := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp key
  exact h x hx

theorem visit_mem : x ∈ visit d xs ↔ x ∈ xs := by cases d <;> simp [visit]

theorem visit_strict (h : Strict xs) (d : Side) :
    (visit d xs).Pairwise fun a b => ahead d a.key b.key ∧ a.key ≠ b.key := by
  have strict := List.pairwise_map.mp h
  cases d <;> simp only [visit, ahead, if_true, reduceCtorEq, if_false, List.pairwise_reverse]
  · exact strict.imp (fun lt => ⟨Nat.le_of_lt lt, Ne.symm (Nat.ne_of_lt lt)⟩)
  · exact strict.imp (fun lt => ⟨Nat.le_of_lt lt, Nat.ne_of_lt lt⟩)

theorem visit_erase (q : Nat) (d : Side) (xs : Rows) :
    visit d (erase q xs) = erase q (visit d xs) := by cases d <;> simp [visit, erase]

theorem top_eq_nil : top d xs = none ↔ xs = [] := by cases d <;> simp [top]

theorem top_append (d : Side) (xs ys : Rows) :
    top d (xs ++ ys) =
      if d = .buy then (top d ys).or (top d xs) else (top d xs).or (top d ys) := by
  cases d <;> simp [top, List.getLast?_append, List.head?_append]

theorem top_unique (h : Strict xs) (mem : x ∈ xs) (best : ∀ y ∈ xs, ahead d x.key y.key) :
    top d xs = some x := by
  have sorted := visit_strict h d
  have live : x ∈ visit d xs := visit_mem.mpr mem
  rw [top_visit]
  cases eq : visit d xs with
  | nil => simp [eq] at live
  | cons a rest =>
    rw [eq] at live sorted
    rcases List.mem_cons.mp live with rfl | other
    · rfl
    · have ⟨dominates, diff⟩ := (List.pairwise_cons.mp sorted).1 x other
      have opp := best a (visit_mem.mp (show a ∈ visit d xs by rw [eq]; simp))
      cases d <;> simp [ahead] at dominates opp <;> omega

theorem top_best (h : Strict xs) (hit : top d xs = some x) :
    ∀ y ∈ xs, ahead d x.key y.key := by
  have sorted := visit_strict h d
  rw [top_visit] at hit
  obtain ⟨ys, eq⟩ := List.head?_eq_some_iff.mp hit
  rw [eq] at sorted
  intro y mem
  have live := visit_mem (d := d) |>.mpr mem
  rw [eq] at live
  rcases List.mem_cons.mp live with rfl | other
  · simp [ahead]
  exact ((List.pairwise_cons.mp sorted).1 y other).1

theorem top_of_subset (h : Strict xs) (sub : ys ⊆ xs) (hs : Strict ys)
    (hit : top d xs = some x) (mem : x ∈ ys) : top d ys = some x :=
  top_unique hs mem (fun y hy => top_best h hit y (sub hy))

theorem top_erase_other (h : Strict xs) (hx : x ∈ xs) (other : top d xs ≠ some x) :
    top d (erase x.key xs) = top d xs := by
  cases hit : top d xs with
  | none => simp [top_eq_nil.mp hit] at hx
  | some y =>
    apply top_of_subset h (erase_sub ..).subset (h.erase _) hit
    have mem := top_mem hit
    exact List.mem_filter.mpr ⟨mem, bne_iff_ne.mpr (fun eq =>
      other (hit.trans (congrArg some (same_key h.nodup mem hx eq))))⟩

theorem strict_perm_eq (a : Strict xs) (b : Strict ys) (perm : xs.Perm ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact perm.nil_eq
  | cons t ts ih =>
    cases ys with
    | nil => simp at perm
    | cons v vs =>
      have left := List.pairwise_cons.mp (List.pairwise_map.mp a)
      have right := List.pairwise_cons.mp (List.pairwise_map.mp b)
      have eq : t = v := by
        have hx := perm.mem_iff.mp (List.mem_cons_self (a := t))
        have hy := perm.mem_iff.mpr (List.mem_cons_self (a := v))
        rcases List.mem_cons.mp hx with same | later
        · exact same
        rcases List.mem_cons.mp hy with same | earlier
        · exact same.symm
        have := left.1 v earlier
        have := right.1 t later
        omega
      subst v
      exact congrArg (List.cons t) (ih (List.pairwise_map.mpr left.2)
        (List.pairwise_map.mpr right.2) perm.cons_inv)

end Rows
end Mazesoba.Storage
