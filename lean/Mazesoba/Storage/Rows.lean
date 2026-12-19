import Mazesoba.Storage.Descent

/-! Level keys move with their level-pool slots. Slot uniqueness across
the two sides is enforced by the shared pool. -/

namespace Mazesoba.Storage

structure Row where
  key : Nat
  slot : Nat
  deriving DecidableEq, Repr

abbrev Rows := List Row

namespace Rows

def keys (xs : Rows) := xs.map Row.key
def Strict (xs : Rows) := (keys xs).Pairwise (· < ·)
def Bounded (w : Width) (xs : Rows) := ∀ x ∈ xs, x.key < 2^w.bits
def index (q : Nat) (xs : Rows) := Node.rank q (keys xs)
def find (q : Nat) (xs : Rows) := xs.find? (fun x => x.key == q)
def exactAt (q i : Nat) (xs : Rows) := xs[i]?.filter (fun x => x.key == q)
def addAt (i : Nat) (x : Row) (xs : Rows) := xs.take i ++ x :: xs.drop i
def insert (x : Row) (xs : Rows) := addAt (index x.key xs) x xs
def erase (q : Nat) (xs : Rows) := xs.filter (fun x => x.key != q)
def top (d : Side) (xs : Rows) := if d = .buy then xs.getLast? else xs.head?
def visit (d : Side) (xs : Rows) := if d = .buy then xs.reverse else xs

variable {xs ys : Rows} {q i : Nat} {x y : Row} {w : Width}

theorem top_visit (d : Side) (xs : Rows) : top d xs = (visit d xs).head? := by
  cases d <;> simp [top, visit]

theorem Strict.nodup (h : Strict xs) : (keys xs).Nodup := h.imp Nat.ne_of_lt

theorem Strict.append (a : Strict xs) (b : Strict ys)
    (sep : ∀ x ∈ xs, ∀ y ∈ ys, x.key < y.key) : Strict (xs ++ ys) := by
  apply List.pairwise_map.mpr
  exact List.pairwise_append.mpr ⟨List.pairwise_map.mp a, List.pairwise_map.mp b, sep⟩

theorem Bounded.keys (h : Bounded w xs) : ∀ k ∈ Rows.keys xs, k < 2^w.bits := by
  intro k mem
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
  exact h _ hx

theorem index_le (q : Nat) (xs : Rows) : index q xs ≤ xs.length := by
  simpa [index, keys] using Node.rank_le q (keys xs)

theorem find_key_iff (h : Strict xs) :
    find q xs = some x ↔ x ∈ xs ∧ x.key = q := by
  constructor
  · intro he
    have ok := List.find?_some he
    exact ⟨List.mem_of_find?_eq_some he, eq_of_beq ok⟩
  · rintro ⟨mem,rfl⟩
    exact find_key h.nodup mem

theorem find_miss : find q xs = none ↔ q ∉ keys xs := by
  simp [find, keys, List.find?_eq_none]

theorem index_hit (h : Strict xs) (hx : x ∈ xs) : xs[index x.key xs]? = some x := by
  obtain ⟨j, lt, rfl⟩ := List.getElem_of_mem hx
  have get := List.getElem?_eq_getElem lt
  have key : (keys xs)[j]? = some xs[j].key := by rw [keys, List.getElem?_map, get]; rfl
  rw [index, Tree.rank_found h key]
  exact get

theorem exactAt_find (h : Strict xs) (q : Nat) : exactAt q (index q xs) xs = find q xs := by
  cases found : find q xs with
  | some x =>
    obtain ⟨mem, rfl⟩ := (find_key_iff h).mp found
    simp [exactAt, index_hit h mem]
  | none =>
    have fresh := find_miss.mp found
    rw [exactAt]
    cases he : xs[index q xs]? with
    | none => rfl
    | some x =>
      obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp he
      have ne : x.key ≠ q := fun e => fresh (List.mem_map.mpr
        ⟨x, eq ▸ List.getElem_mem lt, e⟩)
      simp [ne]

theorem insert_perm (x : Row) (xs : Rows) : (x :: xs).Perm (insert x xs) :=
  List.perm_cons_append_cons x (by rw [List.take_append_drop])

theorem insert_strict (h : Strict xs) (fresh : x.key ∉ keys xs) : Strict (insert x xs) := by
  induction xs with
  | nil => simp [insert, addAt, index, Strict, keys]
  | cons y ys ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp (List.pairwise_map.mp h)
    have later : Strict ys := List.pairwise_map.mpr tail
    have ne : x.key ≠ y.key := fun eq => fresh (by simp [keys, eq])
    have clear : x.key ∉ keys ys := fun mem => fresh (List.mem_cons_of_mem _ mem)
    by_cases lt : y.key < x.key
    · have rec := ih later clear
      have eq : insert x (y::ys) = y :: insert x ys := by
        simp only [insert, addAt, index, keys, List.map_cons, Node.rank_cons, if_pos lt,
          Nat.add_comm 1, List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      rw [eq]
      apply List.pairwise_map.mpr
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_map.mp rec⟩
      intro z hz
      rcases List.mem_cons.mp ((insert_perm x ys).mem_iff.mpr hz) with rfl | mem
      · exact lt
      exact first z mem
    · have all : ∀ z ∈ y::ys, x.key < z.key := by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | mem
        · omega
        exact Nat.lt_trans (by omega) (first z mem)
      have zero : index x.key (y::ys) = 0 := by
        apply Node.rank_zero
        intro k hk
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hk
        exact Nat.le_of_lt (all z hz)
      rw [insert, zero]
      exact List.pairwise_map.mpr (List.pairwise_cons.mpr ⟨all, List.pairwise_map.mp h⟩)

theorem erase_sub (q : Nat) (xs : Rows) : (erase q xs).Sublist xs := List.filter_sublist

theorem Strict.erase (h : Strict xs) (q : Nat) : Strict (Rows.erase q xs) :=
  List.Pairwise.sublist ((erase_sub q xs).map _) h

theorem erase_of_mem (h : Strict xs) (mem : x ∈ xs) : erase x.key xs = List.erase xs x :=
  (erase_filter h.nodup mem).symm

theorem erase_at (h : Strict xs) (he : xs[i]? = some x) :
    xs.eraseIdx i = erase x.key xs := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp he
  rw [erase_of_mem h (List.getElem_mem lt), List.eraseIdx_eq_take_drop_succ]
  have perm : xs = xs.take i ++ xs[i] :: xs.drop (i+1) := by
    rw [← List.drop_eq_getElem_cons lt, List.take_append_drop]
  have unique := nodup_of_keys h.nodup
  generalize xs[i] = y at perm ⊢
  generalize xs.take i = a at perm ⊢
  generalize xs.drop (i+1) = b at perm ⊢
  rw [perm] at unique ⊢
  have fresh : y ∉ a := fun mem => (List.pairwise_append.mp unique).2.2 y mem y
    (List.mem_cons_self) rfl
  rw [List.erase_append_right _ fresh, List.erase_cons_head]

theorem top_index {d : Side} (hit : top d xs = some x) :
    xs[if d = .buy then xs.length - 1 else 0]? = some x := by
  cases d <;> simpa [top, List.getLast?_eq_getElem?, List.head?_eq_getElem?] using hit

theorem top_mem {d : Side} (hit : top d xs = some x) : x ∈ xs := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp (top_index hit)
  exact List.getElem_mem lt

end Rows
end Mazesoba.Storage
