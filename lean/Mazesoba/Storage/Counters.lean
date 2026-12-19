import Mazesoba.Storage.Lookup

/-! A grouped ID table stores a counter in each group and an optional hint
in each live order slot. The update loop follows masked successors until
the destination group. It checks every access and 32-bit operation. -/

namespace Mazesoba.Storage.Id

open Ring

namespace Counters

/-- Sparse storage keeps the model executable even for a 30-bit group index. -/
structure Column where
  values : Std.TreeMap Nat Nat := {}
  deriving Repr

instance : CoeFun Column (fun _ => Nat → Nat) := ⟨fun v k => v.values.getD k 0⟩

def tick (inc : Bool) (v : Nat) : Option Nat :=
  if inc then if v < sentinel then some (v+1) else none
  else if v = 0 then none else some (v-1)

def write (a : Column) (pos val : Nat) : Column := ⟨a.values.insert pos val⟩

theorem read_write (a : Column) (pos val i : Nat) :
    write a pos val i = if i = pos then val else a i := by
  by_cases same : pos = i
  · simp [write, Std.TreeMap.getD_insert, same]
  · simp [write, Std.TreeMap.getD_insert, same, Ne.symm same]

def walk (size last : Nat) (inc : Bool) : Nat → Nat → Column → Option Column
  | 0, i, a => if i = last then some a else none
  | fuel+1, i, a =>
    if i = last then some a
    else if i < size then
      (tick inc (a i)).bind fun v =>
        walk size last inc fuel ((i+1) &&& (size-1)) (write a i v)
    else none

variable {size first last i fuel : Nat} {inc : Bool} {a : Column} {spec : Nat → Nat}

private theorem advance (pow : size.isPowerOfTwo) (home : first < size)
    (within : i < size) (more : rank size first i + 1 < size) :
    (i+1) &&& (size-1) < size ∧
      rank size first ((i+1) &&& (size-1)) = rank size first i + 1 := by
  obtain ⟨k, rfl⟩ := pow
  rw [Nat.and_two_pow_sub_one_eq_mod]
  refine ⟨Nat.mod_lt _ (Nat.pow_pos (by decide)), ?_⟩
  rcases Ring.step home within with step | wrap
  · exact step
  · by_cases lt : i + 1 < 2^k
    · rw [Nat.mod_eq_of_lt lt] at wrap
      unfold rank at more
      split at more <;> omega
    · rw [show i + 1 = 2^k by omega, Nat.mod_self] at wrap
      unfold rank at more
      split at more <;> omega

/-- The untouched suffix is a half-open circular interval. In particular
a walk ending at home has length zero and never visits a group twice. -/
theorem walk_ok (pow : size.isPowerOfTwo) (home : first < size)
    (stop : last < size) (within : i < size)
    (lo : rank size first i ≤ rank size first last)
    (hi : rank size first last ≤ rank size first i + fuel)
    (pending : ∀ g, g < size →
      if rank size first i ≤ rank size first g ∧ rank size first g < rank size first last
      then tick inc (a g) = some (spec g) else a g = spec g) :
    ∃ out, walk size last inc fuel i a = some out ∧ ∀ g, g < size → out g = spec g := by
  induction fuel generalizing i a with
  | zero =>
    have eq := (rank_inj home within stop).mp (by omega)
    subst i
    refine ⟨a, by simp [walk], fun g hg => ?_⟩
    have now := pending g hg
    rwa [if_neg (by omega)] at now
  | succ k ih =>
    rw [walk]
    by_cases endAt : i = last
    · subst i
      refine ⟨a, if_pos rfl, fun g hg => ?_⟩
      have now := pending g hg
      rwa [if_neg (by omega)] at now
    have diff := mt (rank_inj home within stop).mp endAt
    have lt := rank_lt home stop
    have atPos := pending i within
    rw [if_pos (by omega)] at atPos
    obtain ⟨inside, step⟩ := advance pow home within (by omega)
    rw [if_neg endAt, if_pos within, atPos, Option.some_bind]
    apply ih inside (by omega) (by omega)
    intro g hg
    by_cases same : g = i
    · subst g
      rw [if_neg (by omega), read_write, if_pos rfl]
    · have ne := mt (rank_inj home hg within).mp same
      have eq : (rank size first ((i+1) &&& (size-1)) ≤ rank size first g) =
          (rank size first i ≤ rank size first g) := propext (by omega)
      simp only [eq, read_write, if_neg same]
      exact pending g hg

def Agrees (m : Maker) (n : Nat) (xs : Table) (stored : Column) :=
  ∀ g, g < (IdPolicy.grouped m).groups n → stored g = overflow (.grouped m) n xs g

/-- Insertion reuses the saved 32-bit hash. Removal loads the full ID. -/
def update (m : Maker) (n : Nat) (inc : Bool) (x : Cell) (stored : Column) :=
  let size := (IdPolicy.grouped m).groups n
  let hash := if inc then mixId x.key % 2^32 else mixId x.key
  walk size x.addr.group inc size (hash &&& (size-1)) stored

variable {m : Maker} {n : Nat} {xs ys : Table} {x : Cell}

private theorem update_ok (high : n < 2^32) (live : x.addr.Inside (.grouped m) n)
    (changes : ∀ g, g < (IdPolicy.grouped m).groups n →
      if onPath (.grouped m) n x g
      then tick inc (a g) = some (overflow (.grouped m) n ys g)
      else a g = overflow (.grouped m) n ys g) :
    ∃ out, update m n inc x a = some out ∧ Agrees m n ys out := by
  let p := IdPolicy.grouped m
  have pow := p.pow n
  have hs : (if inc then mixId x.key % 2^32 else mixId x.key) &&& (p.groups n - 1) =
      p.home n x.key := by
    have mask (v : Nat) : v &&& (p.groups n - 1) = v % p.groups n := by
      obtain ⟨k, eq⟩ := pow
      rw [eq, Nat.and_two_pow_sub_one_eq_mod]
    rw [mask]
    split
    · exact IdPolicy.grouped_home m high _
    · rfl
  have home := p.home_lt n x.key
  have zero : rank (p.groups n) (p.home n x.key) (p.home n x.key) = 0 := by simp [rank]
  have h := rank_lt home live.1
  unfold update Agrees
  dsimp only
  rw [hs]
  apply walk_ok pow home live.1 home (by omega) (Nat.le_trans (Nat.le_of_lt h) (Nat.le_add_left ..))
  intro g hg
  simp only [zero, Nat.zero_le, true_and]
  exact changes g hg

theorem add (ok : Agrees m n xs a) (high : n < 2^32)
    (room : xs.length < n) (live : x.addr.Inside (.grouped m) n) :
    ∃ out, update m n true x a = some out ∧ Agrees m n (x :: xs) out := by
  apply update_ok high live
  intro g hg
  have limit := counter_bound (.grouped m) (xs := x :: xs) room high g
  rw [counter_insert] at limit
  rw [ok g hg, counter_insert]
  by_cases path : onPath (.grouped m) n x g
  · rw [if_pos path] at limit
    rw [if_pos path, if_pos path, tick, if_pos rfl, if_pos (by unfold sentinel; omega)]
  · simp [path]

theorem sub (ok : Agrees m n xs a) (high : n < 2^32)
    (valid : Sane (.grouped m) n xs) (hx : x ∈ xs) :
    ∃ out, update m n false x a = some out ∧ Agrees m n (xs.erase x) out := by
  apply update_ok high (valid.inside _ hx)
  intro g hg
  rw [ok g hg, counter_erase _ _ hx]
  by_cases path : onPath (.grouped m) n x g <;> simp [path, tick]

end Counters

end Mazesoba.Storage.Id
