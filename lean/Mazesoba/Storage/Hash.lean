import Mazesoba.Storage.Execute

/-! Ready hashes under lane semantics. A vector operation acts on
independent unsigned 64-bit lanes in load order. Only complete blocks of
eight use packs. Scalar tails initialize exactly the live prefix. -/

namespace Mazesoba.Storage

inductive HashMode where
  | scalar | simd
  deriving Repr, DecidableEq

inductive Schedule where
  | block | staggered | twoStage | threeStage
  deriving Repr, DecidableEq

structure Batch where
  mode : HashMode := .simd
  target : Target := .scalar
  schedule : Schedule := .staggered
  prefetchSupported : Bool := true
  deriving Repr, DecidableEq

def Schedule.staged : Schedule → Bool
  | .twoStage | .threeStage => true
  | .block | .staggered => false

/-- C++ checks the index at instantiation, even on builds with no prefetch builtin. -/
def Batch.allowed (batch : Batch) (ids : IdPolicy) : Bool :=
  !batch.schedule.staged || ids != .linear

def Target.hashLanes : Target → Nat
  | .scalar => 1
  | .neon => 2
  | .avx2 => 4
  | .avx512 => 8

theorem pack_sizes (t : Target) :
    t.hashLanes * (8 / t.hashLanes) = 8 ∧ 0 < t.hashLanes := by cases t <;> decide

def hashOf (c : Command) := mixId (commandId c)

def mixPack (cs : List Command) : List Nat :=
  let ids := cs.map fun c => BitVec.ofNat 64 (commandId c)
  let a := ids.map fun (x : BitVec 64) => x ^^^ (x >>> 32)
  let b := a.map fun (x : BitVec 64) => x + (x <<< 11)
  let c := b.map fun (x : BitVec 64) => x ^^^ (x >>> 15)
  let d := c.map fun (x : BitVec 64) => x + (x <<< 7)
  let e := d.map fun (x : BitVec 64) => x ^^^ (x >>> 12)
  let result := e.map fun (x : BitVec 64) => x ^^^ (x >>> 5)
  result.map BitVec.toNat

theorem mix_pack (cs : List Command) : mixPack cs = cs.map hashOf := by
  simp only [mixPack, List.map_map]
  rfl

theorem hash_lane {cs : List Command} {i : Nat} (hi : i < cs.length) :
    (mixPack cs)[i]? = some (mixId (commandId cs[i])) ∧
      mixId (commandId cs[i]) < 2^64 := by
  rw [mix_pack, List.getElem?_map, List.getElem?_eq_getElem hi]
  exact ⟨rfl, BitVec.isLt _⟩

def packs (width : Nat) (cs : List Command) : Nat → List Nat
  | 0 => []
  | n+1 => mixPack (cs.take width) ++ packs width (cs.drop width) n

theorem packs_ok (width n : Nat) (cs : List Command) (len : cs.length = width*n) :
    packs width cs n = cs.map hashOf := by
  induction n generalizing cs with
  | zero =>
    simp only [Nat.mul_zero, List.length_eq_zero_iff] at len
    simp [packs, len]
  | succ n ih =>
    rw [Nat.mul_succ] at len
    rw [packs, mix_pack, ih _ (by rw [List.length_drop]; omega), ← List.map_append,
      List.take_append_drop]

def prepare (batch : Batch) (cs : List Command) : List Nat :=
  let lanes := batch.target.hashLanes
  if batch.mode = .simd ∧ 1 < lanes ∧ cs.length = 8 then packs lanes cs (8 / lanes)
  else cs.map hashOf

theorem prepare_ok (batch : Batch) (cs : List Command) : prepare batch cs = cs.map hashOf := by
  simp only [prepare]
  split
  next h => exact packs_ok _ _ _ (h.2.2.trans (pack_sizes _).1.symm)
  · rfl

theorem prepared_iff (batch : Batch) (cs : List Command) (i : Nat) :
    (prepare batch cs)[i]? = cs[i]?.map hashOf := by rw [prepare_ok, List.getElem?_map]

theorem tail_invalid (batch : Batch) (cs : List Command) {i : Nat} (stale : cs.length ≤ i) :
    (prepare batch cs)[i]? = none := by rw [prepared_iff, List.getElem?_eq_none stale]; rfl

end Mazesoba.Storage
