import Mazesoba.Storage.Candidates

/-! Replace both forward scans in grouped probing with lane masks.
Reordering candidates is harmless only because the final predicate
selects at most one live cell. -/

namespace Mazesoba.Storage.Id

variable {p : Policy} {m : Maker} {n hash id slot : Nat} {xs : Table} {check : Cell → Bool}

def probeStored (count : Nat → Nat) (t : Target) (m : Maker) (n : Nat) (xs : Table) (hash : Nat)
    (check : Cell → Bool) (i : Nat) (first : Option Addr) : Nat → Option Probe
  | 0 => first.map Probe.miss
  | fuel+1 =>
    let p := IdPolicy.grouped m
    let g := Ring.pos (p.groups n) (hash % p.groups n) i
    match scanGroup t m n xs hash g (count g) check with
    | some cell => some (.hit cell)
    | none =>
      let free := first.or (freeLane t m n xs g (count g))
      if free.isSome && count g == 0 then free.map Probe.miss
      else probeStored count t m n xs hash check (i+1) free fuel

def probeGroups (t : Target) (m : Maker) (n : Nat) (xs : Table) :=
  probeStored (overflow (.grouped m) n xs) t m n xs

theorem probe_equiv (h : Sane (.grouped m) n xs) (t : Target)
    (unique : ∀ a ∈ xs, ∀ b ∈ xs, check a = true → check b = true → a = b)
    (hash i : Nat) (first : Option Addr) (fuel : Nat) :
    probeGroups t m n xs hash check i first fuel =
      seek (.grouped m) n xs hash check i first fuel := by
  unfold probeGroups
  induction fuel generalizing first i with
  | zero => rfl
  | succ k ih =>
    rw [probeStored, seek]
    simp only [scan_equiv h t unique, free_equiv, ih]
    rfl

def lookupUsing (count : Nat → Nat) (p : Policy) (n : Nat) (xs : Table) (id hash : Nat) :=
  match p.ids with
  | .linear => lookupHash .linear n xs id hash
  | .grouped m =>
    probeStored count p.search m n xs hash (fun x => x.key == id) 0 none (p.ids.groups n)

def lookupWith (p : Policy) (n : Nat) (xs : Table) :=
  lookupUsing (overflow p.ids n xs) p n xs

theorem lookup_equiv (h : OK p.ids n xs) (id hash : Nat) :
    lookupWith p n xs id hash = lookupHash p.ids n xs id hash := by
  rw [lookupWith, lookupUsing]
  cases he : p.ids with
  | linear => rfl
  | grouped m =>
    rw [he] at h
    exact probe_equiv h.toSane _ (check := fun x => x.key == id)
      (fun _ ha _ hb a b => same_key h.ids ha hb ((eq_of_beq a).trans (eq_of_beq b).symm)) _ _ _ _

theorem ordinary (h : OK p.ids n xs) (id : Nat) :
    lookupWith p n xs id (mixId id) = lookup p.ids n xs id := lookup_equiv h _ _

def slotUsing (count : Nat → Nat) (t : Target) (m : Maker) (n : Nat) (xs : Table) (id slot : Nat) :=
  let result := probeStored count t m n xs (mixId id) (fun x => x.slot == slot)
    0 none ((IdPolicy.grouped m).groups n)
  match result with
  | some (.hit y) => some y
  | _ => none

def slotWith (t : Target) (m : Maker) (n : Nat) (xs : Table) :=
  slotUsing (overflow (.grouped m) n xs) t m n xs

theorem slot_equiv (h : OK (.grouped m) n xs) (t : Target) (id slot : Nat) :
    slotWith t m n xs id slot = bySlot (.grouped m) n xs id slot := by
  have same := probe_equiv h.toSane t (check := fun x => x.slot == slot)
    (fun _ ha _ hb a b => same_key h.slots ha hb ((eq_of_beq a).trans (eq_of_beq b).symm))
    (mixId id) 0 none ((IdPolicy.grouped m).groups n)
  unfold probeGroups at same
  rw [slotWith, slotUsing, same]
  rfl

def makerUsing (count : Nat → Nat) (p : Policy) (n : Nat) (xs : Table) (id slot saved : Nat) :=
  match p.ids with
  | .grouped .bySlot => slotUsing count p.search .bySlot n xs id slot
  | .grouped .bucket =>
    if p.ids.groups n ≤ 2^20 then byAddr xs (Addr.decode saved)
    else slotUsing count p.search .bucket n xs id slot
  | .grouped .homeLane =>
    if saved = 255 then slotUsing count p.search .homeLane n xs id slot
    else byAddr xs ⟨p.ids.home n id, saved⟩
  | _ =>
    match lookupUsing count p n xs id (mixId id) with
    | some (.hit y) => some y
    | _ => none

def makerWith (p : Policy) (n : Nat) (xs : Table) :=
  makerUsing (overflow p.ids n xs) p n xs

theorem maker_equiv (h : OK p.ids n xs) (id slot saved : Nat) :
    makerWith p n xs id slot saved = maker p.ids n xs id slot saved := by
  have full := lookup_equiv h id (mixId id)
  unfold lookupWith at full
  simp only [makerWith, makerUsing, full, maker, lookup]
  cases he : p.ids with
  | linear => rfl
  | grouped m =>
    rw [he] at h
    have slotEq := slot_equiv h p.search id slot
    unfold slotWith at slotEq
    cases m <;> simp only [slotEq] <;> rfl

end Mazesoba.Storage.Id
