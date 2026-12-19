import Mazesoba.Storage.Linear

/-! Grouped deletion leaves all other cells in place. The order node's
optional hint is the projection of its insertion address. -/

namespace Mazesoba.Storage.Id

def Cell.key (x : Cell) := x.data.id
def Cell.slot (x : Cell) := x.data.slot

structure OK (p : IdPolicy) (n : Nat) (xs : Table) : Prop extends Sane p n xs where
  ids : (xs.map Cell.key).Nodup
  slots : (xs.map Cell.slot).Nodup
  count : xs.length ≤ n

variable {p : IdPolicy} {n id slot : Nat} {xs : Table} {x : Cell} {a : Addr}

theorem OK.empty (p : IdPolicy) (n : Nat) : OK p n [] :=
  ⟨sane_empty p n, .nil, .nil, Nat.zero_le n⟩

theorem OK.insert (h : OK p n xs) (v : Vacancy p n xs id a) (fresh : id ∉ xs.map Cell.key)
    (free : slot ∉ xs.map Cell.slot) (room : xs.length < n) :
    OK p n (Id.insert xs a id slot) :=
  ⟨insert_sane h.toSane v slot, List.nodup_cons.mpr ⟨fresh, h.ids⟩,
    List.nodup_cons.mpr ⟨free, h.slots⟩, room⟩

theorem hit_of_mem (h : OK p n xs) (hn : 0 < n) (hi : n < 2^32) (hx : x ∈ xs) :
    lookup p n xs x.data.id = some (.hit x) := by
  obtain ⟨r, eq, good⟩ := lookup_ok h.toSane hn hi h.count x.data.id
  cases r with
  | hit y =>
    have same := same_key h.ids good.1 hx good.2
    rwa [same] at eq
  | miss _ => exact False.elim (good.2 x hx rfl)

theorem miss_of_fresh (h : OK p n xs) (hn : 0 < n) (hi : n < 2^32)
    (fresh : id ∉ xs.map Cell.key) :
    ∃ a, lookup p n xs id = some (.miss a) ∧ Vacancy p n xs id a := by
  obtain ⟨r, eq, good⟩ := lookup_ok h.toSane hn hi h.count id
  cases r with
  | hit y => exact False.elim (fresh (List.mem_map.mpr ⟨y, good.1, good.2⟩))
  | miss a => exact ⟨a, eq, good.1⟩

def Addr.code (a : Addr) := 16 * a.group + a.lane
def Addr.decode (b : Nat) : Addr := ⟨b/16, b%16⟩

def encoded (b : Nat) := b%256 + 256 * (b/256%256) + 65536 * (b/65536%256)

theorem address_fits {m : Maker} (hi : n < 2^32) (ha : a.Inside (.grouped m) n) :
    a.code < 2^34 ∧ Addr.decode a.code = a := by
  obtain ⟨g,l⟩ := a
  have groups := ((IdPolicy.grouped m).sizes hi).2
  simp [Addr.Inside, IdPolicy.lanes, Addr.decode, Addr.code] at *
  omega

theorem three_bytes {m : Maker} (small : (IdPolicy.grouped m).groups n ≤ 2^20)
    (ha : a.Inside (.grouped m) n) : Addr.decode (encoded a.code) = a := by
  obtain ⟨g,l⟩ := a
  simp [Addr.Inside, IdPolicy.lanes, Addr.decode, encoded, Addr.code] at *
  omega

def hint (p : IdPolicy) (n : Nat) (x : Cell) :=
  match p with
  | .grouped .bucket => encoded x.addr.code
  | .grouped .homeLane => if x.addr.group = p.home n x.key then x.addr.lane else 255
  | _ => 0

def makerHint (p : IdPolicy) (n : Nat) (xs : Table) (slot : Nat) : Nat :=
  match xs.find? (fun x => x.slot == slot) with
  | some x => hint p n x
  | none => 0

theorem hint_live (h : OK p n xs) (hx : x ∈ xs) :
    makerHint p n xs x.slot = hint p n x := by rw [makerHint, find_key h.slots hx]

theorem hint_new (p : IdPolicy) (n : Nat) (xs : Table) (a : Addr) (id slot : Nat) :
    makerHint p n (insert xs a id slot) slot = hint p n ⟨a, id, slot⟩ := by
  simp [makerHint, insert, Cell.slot]

def bySlot (p : IdPolicy) (n : Nat) (xs : Table) (id slot : Nat) : Option Cell :=
  match seek p n xs (mixId id) (fun x => x.slot == slot) 0 none (p.groups n) with
  | some (.hit y) => some y
  | _ => none

def byAddr (xs : Table) (a : Addr) := xs.find? (fun x => x.addr == a)

def maker (p : IdPolicy) (n : Nat) (xs : Table) (id slot saved : Nat) : Option Cell :=
  match p with
  | .grouped .bySlot => bySlot p n xs id slot
  | .grouped .bucket =>
    if p.groups n ≤ 2^20 then byAddr xs (Addr.decode saved) else bySlot p n xs id slot
  | .grouped .homeLane =>
    if saved = 255 then bySlot p n xs id slot else byAddr xs ⟨p.home n id, saved⟩
  | _ =>
    match lookup p n xs id with
    | some (.hit y) => some y
    | _ => none

theorem slot_probe (h : OK p n xs) (hn : 0 < n) (hi : n < 2^32) (hx : x ∈ xs) :
    bySlot p n xs x.key x.slot = some x := by
  have check : ∀ y ∈ xs, (y.slot == x.slot) = true ↔ y.data.id = x.key := by
    intro y hy
    rw [beq_iff_eq]
    exact ⟨fun eq => congrArg Cell.key (same_key h.slots hy hx eq),
      fun eq => congrArg Cell.slot (same_key h.ids hy hx eq)⟩
  obtain ⟨r, he, good⟩ := seek_ok h.toSane hn hi h.count check (p.groups n) (Nat.zero_add _)
    (first := none) (fun _ _ lt => by omega) (fun _ _ _ => Nat.zero_le _)
  rw [bySlot, he]
  cases r with
  | miss _ => exact False.elim (good.2 x hx rfl)
  | hit y => exact congrArg some (same_key h.ids good.1 hx good.2)

theorem maker_ok (h : OK p n xs) (hn : 0 < n) (hi : n < 2^32) (hx : x ∈ xs) :
    maker p n xs x.key x.slot (makerHint p n xs x.slot) = some x := by
  have direct : byAddr xs x.addr = some x := find_key h.unique hx
  have full : lookup p n xs x.key = some (.hit x) := hit_of_mem h hn hi hx
  have slot := slot_probe h hn hi hx
  have inside := h.inside x hx
  rw [hint_live h hx]
  match p with
  | .linear | .grouped .byId => simp only [maker, full]
  | .grouped .bySlot => exact slot
  | .grouped .bucket =>
    simp only [maker, hint]
    split
    next small => rw [three_bytes small inside]; exact direct
    · exact slot
  | .grouped .homeLane =>
    have good : x.addr.lane ≠ 255 := by
      have l : x.addr.lane < 12 := inside.2
      omega
    by_cases home : x.addr.group = (IdPolicy.grouped .homeLane).home n x.key
    · simp only [maker, hint, if_true, if_neg good, ← home]
      exact direct
    · simp only [maker, hint, if_neg home, if_true]
      exact slot

def erase (p : IdPolicy) (n : Nat) (xs : Table) (x : Cell) : Option Table :=
  match p with
  | .linear => Linear.erase n xs x
  | .grouped _ => some (xs.erase x)

theorem erase_ok (h : OK p n xs) (hn : 0 < n) (hi : n < 2^32) (hx : x ∈ xs) :
    ∃ ys, erase p n xs x = some ys ∧ OK p n ys ∧
      (ys.map Cell.data).Perm ((xs.erase x).map Cell.data) ∧
      (p ≠ .linear → ys = xs.erase x) := by
  suffices basic : ∃ ys, erase p n xs x = some ys ∧ Sane p n ys ∧
      (ys.map Cell.data).Perm ((xs.erase x).map Cell.data) ∧
      (p ≠ .linear → ys = xs.erase x) by
    obtain ⟨ys, eq, sane, perm, keep⟩ := basic
    refine ⟨ys, eq, ⟨sane, ?_, ?_, ?_⟩, perm, keep⟩
    · have e := (perm.map Binding.id).symm
      simp only [List.map_map] at e
      exact e.nodup (h.ids.sublist ((List.erase_sublist).map Cell.key))
    · have e := (perm.map Binding.slot).symm
      simp only [List.map_map] at e
      exact e.nodup (h.slots.sublist ((List.erase_sublist).map Cell.slot))
    · have len := perm.length_eq
      simp only [List.length_map, List.length_erase_of_mem hx] at len
      have := h.count
      omega
  cases p with
  | linear =>
    obtain ⟨ys, eq, sane, perm⟩ := Linear.erase_ok h.toSane hn hi h.count hx
    exact ⟨ys, eq, sane, perm, by simp⟩
  | grouped m =>
    exact ⟨xs.erase x, rfl, ⟨fun y hy => h.inside y (List.erase_subset hy),
      h.unique.sublist (List.erase_sublist.map _), by simp [ClearPath]⟩, .refl _, fun _ => rfl⟩

theorem hint_erase {m : Maker} {y : Cell} (h : OK (.grouped m) n xs)
    (hy : y ∈ xs) (ne : y ≠ x) :
    makerHint (.grouped m) n (xs.erase x) y.slot = makerHint (.grouped m) n xs y.slot := by
  have mem := (nodup_of_keys h.ids).mem_erase_iff.mpr ⟨ne, hy⟩
  rw [hint_live h hy, makerHint, find_key (h.slots.sublist (List.erase_sublist.map _)) mem]

end Mazesoba.Storage.Id
