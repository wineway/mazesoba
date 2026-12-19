import Mazesoba.Storage.Table

/-! Look up a complete ID or a known maker slot. The fuel is the actual
group count. Exhaustion without a remembered vacancy is a model fault. -/

namespace Mazesoba.Storage.Id
open Ring

def fingerprint (hash : Nat) := max 1 ((hash * 0x9e3779b9 % 2^32) / 2^25)

theorem fingerprint_bounds (hash : Nat) : 1 ≤ fingerprint hash ∧ fingerprint hash < 128 := by
  have h := Nat.mod_lt (hash * 0x9e3779b9) (by decide : 0 < 2^32)
  unfold fingerprint
  omega

def tag (p : IdPolicy) (n hash group : Nat) : Nat :=
  match p with
  | .linear => hash % 2^32
  | .grouped _ => fingerprint (hash % 2^32) + if hash % p.groups n = group then 0 else 128

theorem tag_displaced (m : Maker) (n hash g : Nat) :
    let p := IdPolicy.grouped m
    0 < tag p n hash g ∧ tag p n hash g < 256 ∧
      (128 ≤ tag p n hash g ↔ hash % p.groups n ≠ g) := by
  have h := fingerprint_bounds (hash % 2^32)
  simp only [tag]
  split <;> omega

inductive Probe where
  | hit (cell : Cell)
  | miss (addr : Addr)
  deriving DecidableEq, Repr

def Answer (p : IdPolicy) (n : Nat) (xs : Table) (id : Nat) : Probe → Prop
  | .hit x => x ∈ xs ∧ x.data.id = id
  | .miss a => Vacancy p n xs id a ∧ ∀ x ∈ xs, x.data.id ≠ id

def vacancyAt (p : IdPolicy) (xs : Table) (g : Nat) : Option Addr :=
  ((List.range p.lanes).find? fun l => !xs.any (fun x => x.addr == ⟨g,l⟩)).map (Addr.mk g)

def candidate (p : IdPolicy) (n hash g : Nat) (check : Cell → Bool) (x : Cell) :=
  x.addr.group == g && tag p n (mixId x.data.id) g == tag p n hash g && check x

def seek (p : IdPolicy) (n : Nat) (xs : Table) (hash : Nat) (check : Cell → Bool)
    (i : Nat) (first : Option Addr) : Nat → Option Probe
  | 0 => first.map Probe.miss
  | fuel + 1 =>
    let g := pos (p.groups n) (hash % p.groups n) i
    match xs.find? (candidate p n hash g check) with
    | some cell => some (.hit cell)
    | none =>
      let free := first.or (vacancyAt p xs g)
      if free.isSome && (p == .linear || overflow p n xs g == 0) then free.map Probe.miss
      else seek p n xs hash check (i+1) free fuel

def lookupHash (p : IdPolicy) (n : Nat) (xs : Table) (id hash : Nat) : Option Probe :=
  seek p n xs hash (fun x => x.data.id == id) 0 none (p.groups n)

def lookup (p : IdPolicy) (n : Nat) (xs : Table) (id : Nat) :=
  lookupHash p n xs id (mixId id)

variable {p : IdPolicy} {n id i g : Nat} {xs : Table} {first : Option Addr}
  {check : Cell → Bool}

private theorem vacancy_spec (p : IdPolicy) (xs : Table) (g : Nat) :
    match vacancyAt p xs g with
    | none => ∀ l, l < p.lanes → (⟨g,l⟩ : Addr) ∈ xs.map Cell.addr
    | some a => a.group = g ∧ a.lane < p.lanes ∧ a ∉ xs.map Cell.addr := by
  unfold vacancyAt
  cases eq : (List.range p.lanes).find? (fun l => !xs.any (fun x => x.addr == ⟨g,l⟩)) with
  | none =>
    have h := List.find?_eq_none.mp eq
    simpa using h
  | some l =>
    have lt := List.mem_range.mp (List.mem_of_find?_eq_some eq)
    have free := List.find?_some eq
    simpa [lt] using free

private def Passed (p : IdPolicy) (n : Nat) (xs : Table) (id i : Nat) :=
  ∀ a : Addr, a.Inside p n → rank (p.groups n) (p.home n id) a.group < i → a ∈ xs.map Cell.addr

private def Remember (p : IdPolicy) (n : Nat) (xs : Table) (id i : Nat) : Option Addr → Prop
  | none => Passed p n xs id i
  | some a => Vacancy p n xs id a ∧ rank (p.groups n) (p.home n id) a.group < i

private theorem remember_next (prev : Remember p n xs id i first) (hg : g < p.groups n)
    (eq : rank (p.groups n) (p.home n id) g = i) :
    Remember p n xs id (i+1) (first.or (vacancyAt p xs g)) := by
  cases first with
  | some a =>
    obtain ⟨v, earlier⟩ := prev
    exact ⟨v, Nat.lt_succ_of_lt earlier⟩
  | none =>
    change Passed p n xs id i at prev
    have ok := vacancy_spec p xs g
    cases v : vacancyAt p xs g with
    | none =>
      rw [v] at ok
      intro a ha r
      by_cases old : rank (p.groups n) (p.home n id) a.group < i
      · exact prev a ha old
      have same := (rank_inj (p.home_lt n id) ha.1 hg).mp (by omega)
      obtain ⟨j,l⟩ := a
      change j = g at same
      subst j
      exact ok l ha.2
    | some a =>
      rw [v] at ok
      obtain ⟨ag, al, free⟩ := ok
      refine ⟨⟨⟨ag.symm ▸ hg, al⟩, free, ?_⟩, by rw [ag, eq]; omega⟩
      intro lin j hj path
      apply prev ⟨j,0⟩ ⟨hj, by simp [lin, IdPolicy.lanes]⟩
      change rank (p.groups n) (p.home n id) j < rank (p.groups n) (p.home n id) a.group at path
      simpa only [ag, eq] using path

private def Pending (p : IdPolicy) (n : Nat) (xs : Table) (id i : Nat) :=
  ∀ x ∈ xs, x.data.id = id → i ≤ rank (p.groups n) (p.home n id) x.addr.group

private theorem pending_next (h : Sane p n xs)
    (ok : ∀ x ∈ xs, check x = true ↔ x.data.id = id)
    (prev : Pending p n xs id i) (hg : g < p.groups n)
    (eq : rank (p.groups n) (p.home n id) g = i)
    (no : xs.find? (candidate p n (mixId id) g check) = none) :
    Pending p n xs id (i+1) := by
  intro x hx key
  have prev' := prev x hx key
  apply Nat.lt_of_le_of_ne prev'
  intro he
  have same := (rank_inj (p.home_lt n id) (h.inside x hx).1 hg).mp (he.symm.trans eq.symm)
  exact List.find?_eq_none.mp no x hx (by simp [candidate, same, key, (ok x hx).mpr key])

private theorem done (h : Sane p n xs)
    (eq : rank (p.groups n) (p.home n id) g = i) (pend : Pending p n xs id (i+1))
    (rem : Remember p n xs id (i+1) first)
    (stop : (first.isSome && (p == .linear || overflow p n xs g == 0)) = true) :
    ∃ r, first.map Probe.miss = some r ∧ Answer p n xs id r := by
  cases first with
  | none => simp at stop
  | some a =>
    obtain ⟨v, early⟩ := rem
    refine ⟨.miss a, rfl, v, ?_⟩
    intro x hx key
    have later := pend x hx key
    simp at stop
    rcases stop with lin | zero
    · have lane : a.lane = 0 := by
        have hl := v.inside.2
        simp [lin, IdPolicy.lanes] at hl
        exact hl
      have hit := h.reach x hx lin a.group v.inside.1 (by
        simp only [onPath, key]
        omega)
      apply v.free
      simpa [← lane] using hit
    · have pass : onPath p n x g := by simp only [onPath, key]; omega
      have pos := counter_pos hx pass
      omega

theorem seek_ok (h : Sane p n xs) (hn : 0 < n) (hi : n < 2^32) (le : xs.length ≤ n)
    (ok : ∀ x ∈ xs, check x = true ↔ x.data.id = id)
    (fuel : Nat) (bound : i + fuel = p.groups n)
    (remember : Remember p n xs id i first) (pending : Pending p n xs id i) :
    ∃ r, seek p n xs (mixId id) check i first fuel = some r ∧ Answer p n xs id r := by
  induction fuel generalizing i first with
  | zero =>
    rw [Nat.add_zero] at bound
    subst i
    cases first with
    | none =>
      obtain ⟨a, ha, free⟩ := has_empty p hn hi le
      exact False.elim (free (remember a ha (rank_lt (p.home_lt n id) ha.1)))
    | some a =>
      refine ⟨.miss a, rfl, remember.1, ?_⟩
      intro x hx key
      exact Nat.not_le_of_lt (rank_lt (p.home_lt n id) (h.inside x hx).1) (pending x hx key)
  | succ fuel ih =>
    have lt : i < p.groups n := by omega
    let g := pos (p.groups n) (p.home n id) i
    have hg := pos_lt (p.home_lt n id) lt
    have eq := rank_pos (p.home_lt n id) lt
    rw [seek]
    dsimp only
    cases hit : xs.find? (candidate p n (mixId id) g check) with
    | some cell =>
      have mem := List.mem_of_find?_eq_some hit
      have same := List.find?_some hit
      simp only [candidate, Bool.and_eq_true] at same
      unfold g IdPolicy.home at hit
      rw [hit]
      exact ⟨.hit cell, rfl, mem, (ok cell mem).mp same.2⟩
    | none =>
      have next := pending_next h ok pending hg eq hit
      have kept := remember_next remember hg eq
      unfold g IdPolicy.home at hit
      rw [hit]
      dsimp only
      split
      next stop => exact done h eq next kept stop
      next => exact ih (by omega) kept next

theorem lookup_ok (h : Sane p n xs) (hn : 0 < n) (hi : n < 2^32) (le : xs.length ≤ n)
    (id : Nat) :
    ∃ r, lookup p n xs id = some r ∧ Answer p n xs id r := by
  exact seek_ok h hn hi le (fun x _ => show (x.data.id == id) = true ↔ _ from beq_iff_eq)
    (p.groups n) (Nat.zero_add _) (first := none) (fun _ _ lt => by omega)
    (fun _ _ _ => Nat.zero_le _)

end Mazesoba.Storage.Id
