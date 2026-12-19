import Mazesoba.Storage.Candidates

/-! Replace both forward scans in grouped probing with lane masks.
Reordering candidates is harmless only because the final predicate
selects at most one live cell. -/

namespace Mazesoba.Storage.Id

variable {p : Policy} {m : Maker} {n hash id slot : Nat} {xs : Table} {check : Cell → Bool}

def probeGroups (t : Target) (m : Maker) (n : Nat) (xs : Table) (hash : Nat)
    (check : Cell → Bool) (i : Nat) (first : Option Addr) : Nat → Option Probe
  | 0 => first.map Probe.miss
  | fuel+1 =>
    let p := IdPolicy.grouped m
    let g := Ring.pos (p.groups n) (hash % p.groups n) i
    match scanGroup t m n xs hash g check with
    | some cell => some (.hit cell)
    | none =>
      let free := first.or (freeLane t m n xs g)
      if free.isSome && overflow p n xs g == 0 then free.map Probe.miss
      else probeGroups t m n xs hash check (i+1) free fuel

theorem probe_equiv (h : Sane (.grouped m) n xs) (t : Target)
    (unique : ∀ a ∈ xs, ∀ b ∈ xs, check a = true → check b = true → a = b)
    (hash i : Nat) (first : Option Addr) (fuel : Nat) :
    probeGroups t m n xs hash check i first fuel =
      seek (.grouped m) n xs hash check i first fuel := by
  induction fuel generalizing first i with
  | zero => rfl
  | succ k ih =>
    rw [probeGroups, seek]
    simp only [scan_equiv h t unique, free_equiv, ih]
    rfl

def lookupWith (p : Policy) (n : Nat) (xs : Table) (id hash : Nat) :=
  match p.ids with
  | .linear => lookupHash .linear n xs id hash
  | .grouped m =>
    probeGroups p.search m n xs hash (fun x => x.key == id) 0 none (p.ids.groups n)

theorem lookup_equiv (h : OK p.ids n xs) (id hash : Nat) :
    lookupWith p n xs id hash = lookupHash p.ids n xs id hash := by
  rw [lookupWith]
  cases he : p.ids with
  | linear => rfl
  | grouped m =>
    rw [he] at h
    exact probe_equiv h.toSane _ (check := fun x => x.key == id)
      (fun _ ha _ hb a b => same_key h.ids ha hb ((eq_of_beq a).trans (eq_of_beq b).symm)) _ _ _ _

theorem ordinary (h : OK p.ids n xs) (id : Nat) :
    lookupWith p n xs id (mixId id) = lookup p.ids n xs id := lookup_equiv h _ _

def slotWith (t : Target) (m : Maker) (n : Nat) (xs : Table) (id slot : Nat) :=
  let result := probeGroups t m n xs (mixId id) (fun x => x.slot == slot)
    0 none ((IdPolicy.grouped m).groups n)
  match result with
  | some (.hit y) => some y
  | _ => none

theorem slot_equiv (h : OK (.grouped m) n xs) (t : Target) (id slot : Nat) :
    slotWith t m n xs id slot = bySlot (.grouped m) n xs id slot := by
  rw [slotWith, probe_equiv h.toSane _ (check := fun x => x.slot == slot)
    (fun _ ha _ hb a b => same_key h.slots ha hb ((eq_of_beq a).trans (eq_of_beq b).symm))]
  rfl

def makerWith (p : Policy) (n : Nat) (xs : Table) (id slot saved : Nat) :=
  match p.ids with
  | .grouped .bySlot => slotWith p.search .bySlot n xs id slot
  | .grouped .bucket =>
    if p.ids.groups n ≤ 2^20 then byAddr xs (Addr.decode saved)
    else slotWith p.search .bucket n xs id slot
  | .grouped .homeLane =>
    if saved = 255 then slotWith p.search .homeLane n xs id slot
    else byAddr xs ⟨p.ids.home n id, saved⟩
  | _ =>
    match lookupWith p n xs id (mixId id) with
    | some (.hit y) => some y
    | _ => none

theorem maker_equiv (h : OK p.ids n xs) (id slot saved : Nat) :
    makerWith p n xs id slot saved = maker p.ids n xs id slot saved := by
  simp only [makerWith, lookup_equiv h, maker, lookup]
  cases he : p.ids with
  | linear => rfl
  | grouped m =>
    rw [he] at h
    cases m <;> simp only [slot_equiv h] <;> rfl

end Mazesoba.Storage.Id
