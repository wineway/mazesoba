import Mazesoba.Storage.Fields

/-! The matching loop stores the count and hint columns across commands.
The linear table does not read either column. -/

namespace Mazesoba.Storage.Id.Fields

def Coherent (p : IdPolicy) (n : Nat) (xs : Table) (f : Fields) :=
  match p with
  | .linear => True
  | .grouped m => Valid m n xs f

def reserve (p : IdPolicy) (n : Nat) (f : Fields) (x : Cell) :=
  match p with
  | .linear => some f
  | .grouped m => add m n f x

def release (p : IdPolicy) (n : Nat) (f : Fields) (x : Cell) :=
  match p with
  | .linear => some f
  | .grouped m => remove m n f x

variable {p : IdPolicy} {n : Nat} {xs ys : Table} {x : Cell} {f : Fields} {q : Policy}

theorem clear_ok (p : IdPolicy) (n : Nat) : Coherent p n [] clear := by
  cases p with
  | linear => trivial
  | grouped m => exact clear_valid m n

theorem reserve_ok (v : Coherent p n xs f) (high : n < 2^32) (room : xs.length < n)
    (addr : x.addr.Inside p n) (free : x.slot ∉ xs.map Cell.slot) :
    ∃ out, reserve p n f x = some out ∧ Coherent p n (x :: xs) out := by
  cases p with
  | linear => exact ⟨f, rfl, True.intro⟩
  | grouped m => exact add_valid v high room addr free

theorem release_ok (v : Coherent p n xs f) (ok : OK p n xs) (high : n < 2^32)
    (mem : x ∈ xs) (stable : p ≠ .linear → ys = xs.erase x) :
    ∃ out, release p n f x = some out ∧ Coherent p n ys out := by
  cases p with
  | linear => exact ⟨f, rfl, True.intro⟩
  | grouped m =>
    rw [stable (by simp)]
    exact remove_valid v high ok.toSane mem

theorem lookup_ok (v : Coherent q.ids n xs f) (ok : OK q.ids n xs) (id hash : Nat) :
    lookupUsing f.count q n xs id hash = lookupHash q.ids n xs id hash := by
  rw [lookupUsing]
  cases kind : q.ids with
  | linear => rfl
  | grouped m =>
    rw [kind] at v ok
    exact lookup v ok q.search id hash

theorem ordinary (v : Coherent q.ids n xs f) (ok : OK q.ids n xs) (id : Nat) :
    lookupUsing f.count q n xs id (mixId id) = Id.lookup q.ids n xs id := lookup_ok v ok _ _

theorem maker_ok (v : Coherent q.ids n xs f) (ok : OK q.ids n xs)
    (positive : 0 < n) (high : n < 2^32) (mem : x ∈ xs) :
    makerUsing f.count q n xs x.key x.slot (f.saved x.slot) = some x := by
  have full := lookup_ok v ok x.key (mixId x.key)
  have hit := hit_of_mem ok positive high mem
  change lookupHash q.ids n xs x.key (mixId x.key) = some (.hit x) at hit
  rw [makerUsing, full, hit]
  cases kind : q.ids with
  | linear => rfl
  | grouped m =>
    rw [kind] at v ok
    have slot := probe (m := m) v q.search (mixId x.key) (fun y => y.slot == x.slot)
      0 none ((IdPolicy.grouped m).groups n) (by simp)
    have known := maker v ok positive high mem q.search
    unfold probeGroups at slot
    cases m
    · rfl
    all_goals
      simp only [makerWith, makerUsing, slotUsing] at known
      simp only [slotUsing, slot]
      exact known

end Mazesoba.Storage.Id.Fields
