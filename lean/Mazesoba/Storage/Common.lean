import Mazesoba.Book

/-! Finite address spaces and the policy switches used by the storage model. -/

namespace Mazesoba.Storage

inductive Maker where
  | byId | bySlot | homeLane | bucket
  deriving DecidableEq, Repr

inductive IdPolicy where
  | linear
  | grouped (maker : Maker)
  deriving DecidableEq, Repr

inductive Kind where
  | bplus | btree
  deriving DecidableEq, Repr

inductive Target where
  | scalar | avx512 | avx2 | neon
  deriving DecidableEq, Repr

inductive OrderStorage where
  | flat
  | shared (requested : Nat)
  deriving DecidableEq, Repr

structure Policy where
  hybrid : Bool := true
  start : Nat := 0
  width : Nat := 0
  kind : Kind := .bplus
  ids : IdPolicy := .linear
  search : Target := .scalar
  masked : Bool := false
  split : Bool := false
  storage : OrderStorage := .shared 0
  deriving DecidableEq, Repr

def sentinel : Nat := 2^32 - 1

/-- Zero selects the automatic budget. The snapshot always stores n. -/
def OrderStorage.slots (kind : OrderStorage) (n : Nat) : Nat :=
  match kind with
  | .flat => n
  | .shared k => if k = 0 then min ((5*n+1)/2) sentinel else k

def OrderStorage.Valid (kind : OrderStorage) (n : Nat) : Prop :=
  match kind with
  | .flat => True
  | .shared k => k = 0 ∨ n ≤ k ∧ k ≤ sentinel

theorem OrderStorage.bounds {kind : OrderStorage} {n : Nat} (ok : kind.Valid n)
    (small : n < 2^32) : n ≤ kind.slots n ∧ kind.slots n ≤ sentinel := by
  cases kind with
  | flat => exact ⟨Nat.le_refl _, Nat.le_sub_one_of_lt small⟩
  | shared k =>
    simp only [Valid, slots, sentinel] at *
    split <;> omega

def Policy.OK (p : Policy) (cfg : Config) : Prop :=
  CfgOK cfg ∧ p.start < 2^cfg.priceWidth.bits ∧ p.width ≤ sentinel ∧
  (0 < p.width → p.start + (p.width - 1) < 2^cfg.priceWidth.bits) ∧
  (p.hybrid = false → p.start = 0 ∧ p.width = 0) ∧ p.storage.Valid cfg.capacity

theorem default_ok {cfg : Config} (h : CfgOK cfg) : Policy.OK {} cfg :=
  ⟨h, Nat.pow_pos (by decide), Nat.zero_le _, by simp, by simp, Or.inl rfl⟩

theorem Policy.OK.storage {p : Policy} {cfg : Config} (ok : p.OK cfg) :
    cfg.capacity ≤ p.storage.slots cfg.capacity ∧ p.storage.slots cfg.capacity ≤ sentinel :=
  OrderStorage.bounds ok.2.2.2.2.2 ok.1.2.2.2

variable {α β : Type} {xs ys : List α} {x y : α} {f : α → β}

theorem same_key (unique : (xs.map f).Nodup) (hx : x ∈ xs) (hy : y ∈ xs)
    (eq : f x = f y) : x = y := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp hx with rfl | h
    · rcases List.mem_cons.mp hy with rfl | k
      · rfl
      · exact False.elim (fresh (eq.symm ▸ List.mem_map_of_mem k))
    rcases List.mem_cons.mp hy with rfl | k
    · exact False.elim (fresh (eq ▸ List.mem_map_of_mem h))
    exact ih tail h k

theorem nodup_of_keys (unique : (xs.map f).Nodup) : xs.Nodup :=
  (List.pairwise_map.mp unique).imp fun h eq => h (congrArg f eq)

theorem map_nodup (h : xs.Nodup) (inj : ∀ a b, f a = f b → a = b) :
    (xs.map f).Nodup := List.pairwise_map.mpr (h.imp fun ne eq => ne (inj _ _ eq))

theorem subset_length [DecidableEq α] (h : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp h
    have mem : a ∈ ys := sub (by simp)
    have le := ih (ys := ys.erase a) tail (by
      intro x hx
      have p : x ∈ a :: ys.erase a := (List.perm_cons_erase mem).mem_iff.mp (sub (by simp [hx]))
      exact (List.mem_cons.mp p).resolve_left (by rintro rfl; contradiction))
    have len := (List.perm_cons_erase mem).length_eq
    simp only [List.length_cons] at len ⊢
    omega

theorem find_key [DecidableEq β] (h : (xs.map f).Nodup) (hx : x ∈ xs) :
    xs.find? (fun a => f a == f x) = some x := by
  cases he : xs.find? (fun a => f a == f x) with
  | none => exact False.elim (List.find?_eq_none.mp he x hx (by simp))
  | some y =>
    have key := List.find?_some he
    exact congrArg some (same_key h (List.mem_of_find?_eq_some he) hx (eq_of_beq key))

theorem map_erase [DecidableEq α] [DecidableEq β] (h : (xs.map f).Nodup)
    (hx : x ∈ xs) : (xs.erase x).map f = (xs.map f).erase (f x) := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl | tail
    · simp
    obtain ⟨fresh, unique⟩ := List.nodup_cons.mp h
    have ne : f a ≠ f x := by
      intro he
      exact fresh (he.symm ▸ List.mem_map_of_mem tail)
    have diff : a ≠ x := fun eq => ne (congrArg f eq)
    simp [List.erase_cons, diff, ne, ih unique tail]

theorem erase_filter [DecidableEq α] [DecidableEq β] (h : (xs.map f).Nodup)
    (hx : x ∈ xs) : xs.erase x = xs.filter (fun a => f a != f x) := by
  rw [(nodup_of_keys h).erase_eq_filter]
  apply List.filter_congr
  intro a ha
  apply Bool.eq_iff_iff.mpr
  simp [show f a = f x ↔ a = x from
    ⟨same_key h ha hx, congrArg f⟩]

end Mazesoba.Storage
