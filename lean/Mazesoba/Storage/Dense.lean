import Mazesoba.Storage.Ranges

namespace Mazesoba.Storage.Dense

def bit (p : Policy) (x : Row) := x.key - p.start
def support (p : Policy) (xs : Rows) := xs.map (bit p)
def bits (p : Policy) (d : Side) (xs : Rows) := support p (Rows.visit d xs)

def get (p : Policy) (xs : Rows) (offset : Option Nat) :=
  offset.bind (fun k => Rows.find (p.start+k) xs)

def best (p : Policy) (d : Side) (xs : Rows) :=
  get p xs (Bitmap.best d p.width (bits p d xs))

def pop (p : Policy) (d : Side) (x : Row) (next : Rows) :=
  get p next (Bitmap.pop d p.width (bit p x) (bits p d next))

structure OK (p : Policy) (w : Width) (xs : Rows) : Prop where
  sorted : Rows.Strict xs
  bound : Rows.Bounded w xs
  range : Within p .dense xs

variable {p : Policy} {w : Width} {xs : Rows} {x y : Row} {d : Side}

theorem OK.offset (h : OK p w xs) (hx : x ∈ xs) :
    p.start + bit p x = x.key ∧ bit p x < p.width :=
  ⟨Nat.add_sub_of_le (dense_iff.mp (h.range x hx)).2.1, (dense_iff.mp (h.range x hx)).2.2⟩

theorem OK.unique (h : OK p w xs) : (support p xs).Nodup := by
  apply List.pairwise_map.mpr
  have strict := List.pairwise_map.mp h.sorted
  apply strict.imp_of_mem
  intro a b ha hb lt eq
  exact Nat.ne_of_lt lt (by rw [← (h.offset ha).1, eq, (h.offset hb).1])

theorem OK.bounded (h : OK p w xs) : ∀ k ∈ bits p d xs, k < p.width := by
  intro k mem
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp mem
  exact (h.offset (Rows.visit_mem.mp hy)).2

theorem OK.ordered (h : OK p w xs) (d : Side) : (bits p d xs).Pairwise (ahead d) := by
  apply List.pairwise_map.mpr
  apply (Rows.visit_strict h.sorted d).imp
  intro x y le
  obtain ⟨ord, _⟩ := le
  cases d <;> simp only [ahead, bit, if_true, reduceCtorEq, if_false] at * <;> omega

theorem best_ok (h : OK p w xs) (fit : p.width ≤ sentinel) (d : Side) :
    best p d xs = Rows.top d xs := by
  rw [best, Bitmap.best_ok fit h.bounded (h.ordered d), bits, support,
    List.head?_map, ← Rows.top_visit]
  cases top : Rows.top d xs with
  | none => rfl
  | some a =>
    have live := Rows.top_mem top
    simp [get, (h.offset live).1, (Rows.find_key_iff h.sorted).mpr ⟨live,rfl⟩]

theorem OK.erase (h : OK p w xs) (q : Nat) : OK p w (Rows.erase q xs) :=
  ⟨h.sorted.erase q, fun x hx => h.bound x ((Rows.erase_sub q xs).subset hx),
    fun x hx => h.range x ((Rows.erase_sub q xs).subset hx)⟩

theorem bit_tail (h : OK p w xs) (top : Rows.top d xs = some x) :
    bits p d xs = bit p x :: bits p d (Rows.erase x.key xs) := by
  have unique : ((Rows.visit d xs).map Row.key).Nodup :=
    List.pairwise_map.mpr ((Rows.visit_strict h.sorted d).imp fun a => a.2)
  rw [Rows.top_visit] at top
  have mem := List.mem_of_mem_head? top
  have eq : Rows.erase x.key (Rows.visit d xs) = List.erase (Rows.visit d xs) x :=
    (erase_filter unique mem).symm
  obtain ⟨ys, head⟩ := List.head?_eq_some_iff.mp top
  rw [bits, bits, Rows.visit_erase, eq, head, List.erase_cons_head]
  rfl

theorem pop_ok (h : OK p w xs) (fit : p.width ≤ sentinel) (top : Rows.top d xs = some x) :
    pop p d x (Rows.erase x.key xs) = Rows.top d (Rows.erase x.key xs) := by
  have old := bit_tail h top
  have sorted := h.ordered d
  have range := h.bounded (d := d)
  rw [old] at sorted range
  rw [pop, (Bitmap.pop_ok fit range sorted).1, ← best_ok (h.erase _) fit d]
  rfl

theorem insert_bit (fresh : x.key ∉ Rows.keys xs) (valid : p.zone x.key = .dense)
    (h : OK p w xs) :
    Bitmap.alter true (Bitmap.marked (support p xs)) (bit p x) =
      Bitmap.marked (support p (Rows.insert x xs)) := by
  have absent : bit p x ∉ support p xs := by
    intro mem
    obtain ⟨y, hy, eq⟩ := List.mem_map.mp mem
    have key := (h.offset hy).1
    have start := (dense_iff.mp valid).2.1
    have equal : y.key = x.key := by rw [← key, eq, bit, Nat.add_sub_of_le start]
    exact fresh (List.mem_map.mpr ⟨_, hy, equal⟩)
  have perm := (Rows.insert_perm x xs).map (bit p)
  exact (Bitmap.alter_ok true absent).trans (Bitmap.same_support (fun _ => perm.mem_iff))

theorem erase_bit (h : OK p w xs) (live : x ∈ xs) :
    Bitmap.alter false (Bitmap.marked (support p xs)) (bit p x) =
      Bitmap.marked (support p (Rows.erase x.key xs)) := by
  have perm := (List.perm_cons_erase live).map (bit p)
  have free := (List.nodup_cons.mp (perm.nodup h.unique)).1
  rw [Rows.erase_of_mem h.sorted live, Bitmap.same_support (xs := support p xs)
    (ys := (x :: List.erase xs x).map (bit p)) (fun _ => perm.mem_iff)]
  exact Bitmap.alter_ok false free

/-! The same one-subtraction arithmetic as a probing ring works for
arbitrary nonzero widths. The lower guard is discharged before narrowing. -/

def cell (p : Policy) (head : Nat) (x : Row) :=
  Ring.pos p.width head (bit p x)

theorem cell_safe {head : Nat} (fit : p.width ≤ sentinel) (cut : head < p.width)
    (inside : p.zone x.key = .dense) :
    head + bit p x < 2^64 ∧ cell p head x < p.width ∧
      p.start + Ring.rank p.width head (cell p head x) = x.key := by
  obtain ⟨_, lo, bound⟩ := dense_iff.mp inside
  have small : bit p x < p.width := bound
  refine ⟨?_, Ring.pos_lt cut small, ?_⟩
  · unfold sentinel at fit
    omega
  · rw [cell, Ring.rank_pos cut small, bit, Nat.add_sub_of_le lo]

def turn (right : Bool) (width head distance : Nat) :=
  if distance > width then 0
  else Ring.pos width head (if right then distance else width - distance)

variable {width head lo key dist : Nat}

theorem turn_lt (cut : head < width) (right : Bool) (distance : Nat) :
    turn right width head distance < width := by
  unfold turn Ring.pos
  split <;> repeat' split
  all_goals omega

theorem overlap_right (cut : head < width) (old : key < lo + width)
    (stay : lo + dist ≤ key) :
    Ring.pos width (turn true width head dist) (key - (lo + dist)) =
      Ring.pos width head (key - lo) := by
  simp only [turn, if_true, Ring.pos, if_neg (show ¬dist > width by omega)]
  split <;> repeat' split
  all_goals omega

theorem overlap_left (cut : head < width) (old : lo ≤ key)
    (stay : key + dist < lo + width) (safe : dist ≤ lo) :
    Ring.pos width (turn false width head dist) (key - (lo - dist)) =
      Ring.pos width head (key - lo) := by
  simp only [turn, Bool.false_eq_true, if_false, Ring.pos, if_neg (show ¬dist > width by omega)]
  split <;> repeat' split
  all_goals omega

theorem reuse_right (cut : head < width) (moving : 0 < dist) (small : dist ≤ width) :
    Ring.pos width (turn true width head dist) (width - 1) =
      Ring.pos width head (dist - 1) := by
  simp only [turn, if_true, Ring.pos, if_neg (Nat.not_lt.mpr small)]
  split <;> repeat' split
  all_goals omega

theorem reuse_left (cut : head < width) (small : dist ≤ width) :
    Ring.pos width (turn false width head dist) 0 =
      Ring.pos width head (width - dist) := by
  simp only [turn, Bool.false_eq_true, if_false, Ring.pos, if_neg (Nat.not_lt.mpr small)]
  split <;> repeat' split
  all_goals omega

end Mazesoba.Storage.Dense
