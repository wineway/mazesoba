import Mazesoba.Storage.BitScan

/-! Probe a group by increasing set-bit index and compare the full ID
or the known maker slot. Counter bytes are visible to the vector load. -/

namespace Mazesoba.Storage.Id

variable {m : Maker} {n g i hash count : Nat} {xs : Table} {x : Cell} {check : Cell → Bool}

def bytes (m : Maker) (n : Nat) (xs : Table) (g count : Nat) :=
  bytesAt (.grouped m) n xs g (fun j => (count >>> (8*j)) % 256)

def hitMask (t : Target) (m : Maker) (n : Nat) (xs : Table) (g hash count : Nat) :=
  tagMask t (bytes m n xs g count) (tag (.grouped m) n hash g)

theorem active_lane {t : Target} (set : (hitMask t m n xs g hash count).testBit i = true) :
    i < 12 ∧ ∃ c ∈ xs, c.addr = ⟨g,i⟩ ∧ byAddr xs ⟨g,i⟩ = some c := by
  have ⟨lt, eq⟩ := (tagMask_iff ..).mp set
  refine ⟨lt, ?_⟩
  simp only [bytes, bytesAt, if_pos lt] at eq
  cases lookup : byAddr xs ⟨g,i⟩ with
  | none =>
    rw [lookup] at eq
    exact False.elim (Nat.ne_of_gt (tag_displaced m n hash g).1 eq.symm)
  | some c =>
    have same := List.find?_some lookup
    exact ⟨c, List.mem_of_find?_eq_some lookup, eq_of_beq same, rfl⟩

def testLane (xs : Table) (g mask : Nat) (check : Cell → Bool) (i : Nat) :=
  if mask.testBit i then (byAddr xs ⟨g,i⟩).filter check else none

def scanGroup (t : Target) (m : Maker) (n : Nat) (xs : Table) (hash g count : Nat)
    (check : Cell → Bool) :=
  let hits := hitMask t m n xs g hash count
  (lanes hits 12).findSome? (testLane xs g hits check)

private theorem scan_order (t : Target) (m : Maker) (n : Nat) (xs : Table)
    (hash g count : Nat) (check : Cell → Bool) :
    scanGroup t m n xs hash g count check =
      (List.range 12).findSome? (testLane xs g (hitMask t m n xs g hash count) check) := by
  have filter (mask : Nat) (is : List Nat) :
      (is.filter mask.testBit).findSome? (testLane xs g mask check) =
        is.findSome? (testLane xs g mask check) := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [List.filter_cons, List.findSome?_cons]
      split
      · rw [List.findSome?_cons, ih]
      next no => simp only [testLane, if_neg no] at *; exact ih
  simp only [scanGroup, hitMask, lanes_ok, filter]

theorem selected (h : Sane (.grouped m) n xs) (t : Target) :
    testLane xs g (hitMask t m n xs g hash count) check i = some x ↔
      x ∈ xs ∧ x.addr = ⟨g,i⟩ ∧ candidate (.grouped m) n hash g check x = true := by
  have matchTag (mem : x ∈ xs) (addr : x.addr = ⟨g,i⟩) :
      (hitMask t m n xs g hash count).testBit i = true ↔
      tag (.grouped m) n (mixId x.key) g = tag (.grouped m) n hash g := by
    obtain ⟨rfl,rfl⟩ : x.addr.group = g ∧ x.addr.lane = i :=
      ⟨congrArg Addr.group addr, congrArg Addr.lane addr⟩
    simp only [hitMask, bytes, live_tag h mem]
  rw [testLane]
  constructor
  · split
    next hit =>
      intro found
      obtain ⟨c, mem, addr, he⟩ := (active_lane hit).2
      rw [he, Option.filter_eq_some] at found
      have eq : c = x := by simpa using found.1
      subst c
      have same := (matchTag mem addr).mp hit
      unfold Cell.key at same
      exact ⟨mem, addr, by simp [candidate, addr, same, found.2]⟩
    · intro bad; contradiction
  · rintro ⟨mem, addr, ok⟩
    simp only [candidate, Bool.and_eq_true, beq_iff_eq] at ok
    have hit := (matchTag mem addr).mpr ok.1.2
    have found : byAddr xs x.addr = some x := find_key h.unique mem
    rw [if_pos hit, ← addr, found, Option.filter_eq_some]
    exact ⟨rfl, ok.2⟩

theorem scan_equiv (h : Sane (.grouped m) n xs) (t : Target)
    (unique : ∀ a ∈ xs, ∀ b ∈ xs, check a = true → check b = true → a = b) :
    scanGroup t m n xs hash g count check =
      xs.find? (candidate (.grouped m) n hash g check) := by
  rw [scan_order]
  cases result : (List.range 12).findSome? (testLane xs g
      (hitMask t m n xs g hash count) check) with
  | none =>
    symm
    apply List.find?_eq_none.mpr
    intro x mem ok
    have eq := ok
    simp only [candidate, Bool.and_eq_true, beq_iff_eq] at eq
    have present := (selected (g := g) (hash := hash) (check := check) (i := x.addr.lane) (count := count)
      h t).mpr ⟨mem, by rw [← eq.1.1], ok⟩
    have nil := List.findSome?_eq_none_iff.mp result x.addr.lane
      (List.mem_range.mpr (h.inside _ mem).2)
    rw [present] at nil
    contradiction
  | some x =>
    obtain ⟨i, _, he⟩ := List.exists_of_findSome?_eq_some result
    obtain ⟨mem, _, ok⟩ := (selected h t).mp he
    cases found : xs.find? (candidate (.grouped m) n hash g check) with
    | none => exact False.elim (List.find?_eq_none.mp found x mem ok)
    | some y =>
      have yes := List.find?_some found
      simp only [candidate, Bool.and_eq_true] at ok yes
      exact congrArg some (unique x mem y (List.mem_of_find?_eq_some found) ok.2 yes.2)

def freeLane (t : Target) (m : Maker) (n : Nat) (xs : Table) (g count : Nat) :=
  let free := tagMask t (bytes m n xs g count) 0
  (firstLane free).map (Addr.mk g)

theorem free_equiv (t : Target) (m : Maker) (n : Nat) (xs : Table) (g count : Nat) :
    freeLane t m n xs g count = vacancyAt (.grouped m) xs g := by
  have same (is : List Nat) (inside : ∀ i ∈ is, i < 12) :
      is.find? (fun i => (tagMask t (bytes m n xs g count) 0).testBit i) =
        is.find? (fun i => !xs.any (fun x => x.addr == ⟨g,i⟩)) := by
    induction is with
    | nil => rfl
    | cons a as' ih =>
      have head : (tagMask t (bytes m n xs g count) 0).testBit a =
          (!xs.any (fun x => x.addr == ⟨g,a⟩)) := by
        apply Bool.eq_iff_iff.mpr
        simp [bytes, zero_tag, inside a (by simp)]
      rw [List.find?_cons, List.find?_cons, head, ih (fun i hi => inside i (by simp [hi]))]
  simp only [freeLane, first_lane]
  exact congrArg (Option.map (Addr.mk g)) (same (List.range 12) (fun i hi => List.mem_range.mp hi))

end Mazesoba.Storage.Id
