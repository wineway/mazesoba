import Mazesoba.Storage.Counters

/-! Incrementally maintained fields for the grouped table. Erasure can
leave stale hints in released slots. A later insertion overwrites them. -/

namespace Mazesoba.Storage.Id

open Ring

structure Fields where
  count : Counters.Column
  saved : Counters.Column
  deriving Repr

namespace Fields

def clear : Fields := ⟨{}, {}⟩

structure Valid (m : Maker) (n : Nat) (xs : Table) (f : Fields) : Prop where
  counts : Counters.Agrees m n xs f.count
  hints : ∀ x ∈ xs, f.saved x.slot = hint (.grouped m) n x

def add (m : Maker) (n : Nat) (f : Fields) (x : Cell) : Option Fields :=
  (Counters.update m n true x f.count).map fun new =>
    ⟨new, Counters.write f.saved x.slot (hint (.grouped m) n x)⟩

def remove (m : Maker) (n : Nat) (f : Fields) (x : Cell) : Option Fields :=
  if 128 ≤ tag (.grouped m) n (mixId x.key) x.addr.group then
    (Counters.update m n false x f.count).map fun new => ⟨new, f.saved⟩
  else some f

variable {m : Maker} {n : Nat} {xs : Table} {x : Cell} {f : Fields}

theorem clear_valid (m : Maker) (n : Nat) : Valid m n [] clear :=
  ⟨fun _ _ => rfl, by simp⟩

theorem add_valid (v : Valid m n xs f) (high : n < 2^32)
    (room : xs.length < n) (live : x.addr.Inside (.grouped m) n)
    (free : x.slot ∉ xs.map Cell.slot) :
    ∃ out, add m n f x = some out ∧ Valid m n (x :: xs) out := by
  obtain ⟨a, eq, agree⟩ := Counters.add v.counts high room live
  refine ⟨⟨a, Counters.write f.saved x.slot (hint (.grouped m) n x)⟩,
    by simp [add, eq], agree, ?_⟩
  intro y hy
  rcases List.mem_cons.mp hy with rfl | old
  · simp [Counters.read_write]
  · have diff : y.slot ≠ x.slot := fun same => free (List.mem_map.mpr ⟨_, old, same⟩)
    simp [Counters.read_write, diff, v.hints _ old]

theorem remove_valid (v : Valid m n xs f) (high : n < 2^32)
    (ok : Sane (.grouped m) n xs) (mem : x ∈ xs) :
    ∃ out, remove m n f x = some out ∧ Valid m n (xs.erase x) out := by
  have hints : ∀ y ∈ xs.erase x, f.saved y.slot = hint (.grouped m) n y :=
    fun y hy => v.hints _ (List.erase_subset hy)
  rw [remove]
  split
  · obtain ⟨a, eq, valid⟩ := Counters.sub v.counts high ok mem
    exact ⟨⟨a, f.saved⟩, by simp [eq], valid, hints⟩
  next home =>
    have eq : (IdPolicy.grouped m).home n x.data.id = x.addr.group :=
      Classical.byContradiction fun h => home ((tag_displaced ..).2.2.mpr h)
    refine ⟨f, rfl, ?_, hints⟩
    intro g hg
    have short : ¬onPath (.grouped m) n x g := by simp [onPath, eq, rank]
    rw [v.counts g hg, counter_erase _ _ mem, if_neg short, Nat.add_zero]

/-- The stopping condition reads the stored count. Every visited group
has a valid address, including after wraparound. -/
theorem probe (v : Valid m n xs f) (t : Target) (hash : Nat) (check : Cell → Bool)
    (i : Nat) (first : Option Addr) (fuel : Nat)
    (bound : i + fuel ≤ (IdPolicy.grouped m).groups n) :
    probeStored f.count t m n xs hash check i first fuel =
      probeGroups t m n xs hash check i first fuel := by
  unfold probeGroups
  induction fuel generalizing i first with
  | zero => rfl
  | succ k ih =>
    let p := IdPolicy.grouped m
    have within : i < p.groups n := Nat.lt_of_lt_of_le (by omega) bound
    have valid := pos_lt (Nat.mod_lt hash (p.positive n)) within
    rw [probeStored, probeStored]
    unfold p at valid
    simp only [v.counts _ valid, ih (i+1) _ (by omega)]

theorem lookup (v : Valid m n xs f) (ok : OK (.grouped m) n xs) (t : Target)
    (id hash : Nat) :
    probeStored f.count t m n xs hash (fun x => x.key == id) 0 none
      ((IdPolicy.grouped m).groups n) = lookupHash (.grouped m) n xs id hash := by
  rw [probe v _ _ _ _ _ _ (by simp)]
  exact lookup_equiv (p := {ids := .grouped m, search := t}) ok _ _

theorem maker (v : Valid m n xs f) (ok : OK (.grouped m) n xs)
    (positive : 0 < n) (high : n < 2^32) (mem : x ∈ xs) (t : Target) :
    makerWith {ids := .grouped m, search := t} n xs x.key x.slot (f.saved x.slot) = some x := by
  rw [maker_equiv ok, v.hints _ mem, ← hint_live ok mem]
  exact maker_ok ok positive high mem

end Fields
end Mazesoba.Storage.Id
