import Mazesoba.Storage.History

/-! Test-only replay of observations from tests/lean_storage.cpp. -/

open Mazesoba Mazesoba.Storage

namespace StorageCheck

abbrev Check := Except String

def number (s : String) : Check Nat := do
  let some n := s.toNat? | throw s!"invalid number {s}"
  return n

def row (w : Width) (i : Nat) : Row :=
  match w with
  | .w64 => ⟨2^63 - 512 + i, i⟩
  | .w128 => ⟨2^127 + i / 19 * 2^64 + i, i⟩

def slot (r : Option Row) : Nat := (r.map Row.slot).getD sentinel

def treeStep {p : Policy} {w : Width} (z : Sparse p w) (fields : List String) :
    Check (Sparse p w) := do
  match fields with
  | "V" :: slots =>
    let expected := (← slots.mapM number).map (row w)
    unless z.visit .sell = some expected && z.visit .buy = some expected.reverse do
      throw "tree traversal mismatch"
    return z
  | [op, key, count, lo, hi] =>
    let i ← number key
    let x := row w i
    let before ← match op with
      | "I" => pure none
      | "H" | "E" | "L" | "R" => pure (some x)
      | _ => throw "unknown tree operation"
    unless z.find x.key = some before do throw "tree search mismatch"
    let computed := match op with
      | "I" => z.put x
      | "H" => z.put {x with slot := sentinel}
      | "E" => z.erase x.key
      | "L" => z.pop .sell
      | _ => z.pop .buy
    let some out := computed | throw "tree mutation fault"
    let expected := if op == "I" || op == "H" then some x else none
    unless out.find x.key = some expected do throw "tree key or slot mismatch"
    unless out.root.nodes = (← number count) do throw s!"tree node count mismatch {out.root.nodes}"
    unless (out.best .sell).map slot = some (← number lo) &&
        (out.best .buy).map slot = some (← number hi) do throw "tree endpoint mismatch"
    return out
  | _ => throw "malformed tree operation"

def bucket (p : IdPolicy) (a : Id.Addr) :=
  if p = .linear then a.group else a.code

def checkHints (p : Policy) (n : Nat) (xs : Id.Table) (saved : Id.Fields) (x : Id.Cell)
    (fields : List String) : Check Unit := do
  if p.ids = .linear then
    unless fields = [] do throw "unexpected linear hint"
    return
  let [lane, addr] := fields | throw "missing grouped hint"
  for m in [Maker.byId, .bySlot, .homeLane, .bucket] do
    let policy := {p with ids := .grouped m}
    let hint ← match m with
      | .bucket => number addr
      | .homeLane => number lane
      | _ => pure 0
    unless Id.makerHint policy.ids n xs x.slot = hint do throw "stored maker hint mismatch"
    if policy.ids = p.ids && saved.saved x.slot != hint then throw "unmaintained maker hint"
    unless Id.makerUsing saved.count policy n xs x.key x.slot hint = some x do
      throw "maker lookup mismatch"

def idStep (p : Policy) (n : Nat) (xs : Id.Table) (saved : Id.Fields) (fields : List String) :
    Check (Id.Table × Id.Fields) := do
  let op :: key :: slot :: bucketCode :: hash :: hints := fields | throw "malformed ID operation"
  let id ← number key
  let pos ← number slot
  let want ← number bucketCode
  unless mixId id = (← number hash) do throw "mix_id mismatch"
  let some loc := Id.lookup p.ids n xs id | throw "scalar ID lookup fault"
  for target in [Target.scalar, .avx2, .avx512, .neon] do
    unless Id.lookupUsing saved.count {p with search := target} n xs id (mixId id) = some loc do
      throw "group mask mismatch"
  match loc with
  | .miss a =>
    unless bucket p.ids a = want do throw "vacant bucket mismatch"
    if op == "Q" && pos == sentinel && hints.isEmpty then return (xs, saved)
    unless op == "I" && pos < n do throw "unexpected ID miss"
    let out := Id.insert xs a id pos
    let some next := Id.Fields.reserve p.ids n saved ⟨a, id, pos⟩ | throw "increment fault"
    checkHints p n out next ⟨a, id, pos⟩ hints
    return (out, next)
  | .hit x =>
    unless bucket p.ids x.addr = want && x.slot = pos do throw "live bucket mismatch"
    checkHints p n xs saved x hints
    if op == "Q" then return (xs, saved)
    unless op == "E" do throw "unexpected ID hit"
    let some out := Id.erase p.ids n xs x | throw "ID erase fault"
    let some next := Id.Fields.release p.ids n saved x | throw "decrement fault"
    return (out, next)

def bitmapStep (width : Nat) (xs : List Nat) (image : Bitmap.Image) (fields : List String) :
    Check (List Nat × Bitmap.Image) := do
  let [op, index, lo, hi] := fields | throw "malformed bitmap operation"
  let i ← number index
  unless op == "Q" || i < width do throw "bitmap index exceeds width"
  let out ← match op with
    | "Q" => pure xs
    | "S" => pure (i :: xs)
    | "L" | "R" | "Z" => pure (xs.erase i)
    | _ => throw "unknown bitmap operation"
  let low ← number lo
  let high ← number hi
  let next := if op == "Q" then image else image.change width (op == "S") i
  if op != "Q" then
    let after := Bitmap.alter (op == "S") (Bitmap.marked xs) i
    for h in [:Bitmap.depth width] do
      let g := Bitmap.group (h+1) i
      unless next.read h g = Bitmap.word after h g &&
          next.read h g = Bitmap.word (Bitmap.marked out) h g do
        throw "bitmap path mismatch"
  let sorted := out.mergeSort
  for d in [Side.buy, .sell] do
    let expected := if d = .buy then high else low
    unless (next.best d width).getD sentinel = expected &&
        next.best d width = Bitmap.best d width out do throw "bitmap best mismatch"
    unless next.visit d (Bitmap.depth width) 0 = (if d = .buy then sorted.reverse else sorted) do
      throw "bitmap walk mismatch"
    if (d = .buy && op == "R") || (d = .sell && op == "L") then
      unless image.best d width = some i && next.pop d width i = Bitmap.pop d width i out &&
          (next.pop d width i).getD sentinel = expected do throw "bitmap pop mismatch"
  return (out, next)

/-- Replay C++ allocator decisions without using its reported slot as the
allocation input. The tail and previously maintained masks determine it. -/
def orderStep (n : Nat) (p : SharedPool) (fields : List String) : Check SharedPool := do
  match fields with
  | ["A", hint, slot, count] =>
    let t ← number hint
    let tail := if t = sentinel then none else some t
    unless p.count < n && (t == sentinel || p.live t) do throw "invalid order tail or size"
    let some (x, out) := p.acquire tail | throw "order allocation fault"
    unless x = (← number slot) do throw "order slot mismatch"
    unless x < p.limit && !p.live x && out.live x do throw "allocated slot was unavailable"
    unless out.count = (← number count) do throw "order count mismatch"
    return out
  | ["F", slot, count] =>
    let x ← number slot
    let some out := p.release x | throw "order release fault"
    unless !out.live x && out.count == (← number count) do throw "order release mismatch"
    return out
  | ["C", count] =>
    let out := p.reset
    unless out.count == (← number count) && out.vacancy.isNone && out.arena.unused == 0 &&
        out.arena.empty.isEmpty && (out.arena.bits.best .sell (Blocks.width out.limit)).isNone do
      throw "order reset mismatch"
    return out
  | _ => throw "malformed order operation"

inductive Fixture where
  | start
  | tree (p : Policy) (w : Width) (z : Sparse p w) (cap : Nat) (arena : Arena.State)
      (deep splitHit : Bool)
  | ids (p : Policy) (n : Nat) (xs : Id.Table) (stored : Id.Fields)
  | orders (n : Nat) (pool : SharedPool)
  | bits (width : Nat) (xs : List Nat) (image : Bitmap.Image)

def finishCase (state : Fixture) : Check Unit := do
  match state with
  | .start => return
  | .tree _ _ z _ arena deep splitHit =>
    unless deep && splitHit && z.rows.isEmpty && z.root.nodes == 0 && arena.pool.size == 0 do
      throw "missing multilevel tree, hit split or root contraction"
  | .ids _ _ xs _ => unless xs.isEmpty do throw "live IDs at end of case"
  | .orders _ pool => unless pool.count = 0 do throw "live orders at end of case"
  | .bits _ xs _ => unless xs.isEmpty do throw "occupied bits at end of case"

def advance (state : Fixture) (tokens : List String) : Check Fixture := do
  match tokens with
  | ["T", tree, bits, entries, capacity] =>
    finishCase state
    let w ← match bits with
      | "64" => pure Width.w64
      | "128" => pure Width.w128
      | _ => throw "invalid key width"
    let k ← match tree with
      | "bplus" => pure Kind.bplus
      | "btree" => pure Kind.btree
      | _ => throw "invalid tree kind"
    let p : Policy := {kind := k, search := .avx512, masked := true, split := true}
    let cap ← number capacity
    unless p.capacity w (← number entries) = cap do throw "arena capacity mismatch"
    return .tree p w (.blank p w) cap {} false false
  | ["D", table, capacity] =>
    finishCase state
    let ids ← match table with
      | "linear" => pure IdPolicy.linear
      | "grouped" => pure (IdPolicy.grouped Maker.bucket)
      | _ => throw "invalid ID policy"
    return .ids {ids, search := .neon} (← number capacity) [] .clear
  | ["O", capacity, requested, slots] =>
    finishCase state
    let n ← number capacity
    let k ← number requested
    unless 0 < n && n ≤ sentinel && (k == 0 || (n ≤ k && k ≤ sentinel)) do
      throw "invalid order budget"
    let .shared pool := OrderPool.init (.shared k) n | throw "missing shared pool"
    unless pool.limit = (← number slots) do throw "order budget mismatch"
    return .orders n pool
  | ["B", width] =>
    finishCase state
    return .bits (← number width) [] {}
  | _ =>
    match state with
    | .start => throw "missing structure header"
    | .tree p w z cap arena deep hit =>
      let out ← treeStep z tokens
      let grows := tokens.head? == some "H" || tokens.head? == some "I"
      let some next := (if grows then arena.reserve cap out.root.nodes
          else arena.release out.root.nodes) | throw "tree allocation fault"
      unless next.pool.size = out.root.nodes do throw "node pool count mismatch"
      let names := out.chain.names
      let q := out.chain.links
      unless names.length = out.root.leafCount &&
          q.next.walk names names.length q.next.start = some names &&
          q.prev.walk names.reverse names.length q.prev.start = some names.reverse do
        throw "maintained leaf chain mismatch"
      for slots in [next.live, next.live.reverse] do
        let placed := Arena.assign out slots
        unless placed.slots = slots && placed.leaves.map Prod.fst = names do
          throw "assigned leaf count mismatch"
        for (name, slot) in placed.leaves do
          unless placed.resolve name = some slot && next.pool.live slot do
            throw "unresolved leaf slot"
      return .tree p w out cap next (deep || out.root.height ≥ 2)
        (hit || (tokens.head? == some "H" && z.root.nodes < out.root.nodes))
    | .ids p n xs stored =>
      let (out, next) ← idStep p n xs stored tokens
      if p.ids ≠ .linear then
        for g in [:p.ids.groups n] do
          unless next.count g = Id.overflow p.ids n out g do throw "group counter mismatch"
      return .ids p n out next
    | .orders n pool => return .orders n (← orderStep n pool tokens)
    | .bits width xs image =>
      let (out, next) ← bitmapStep width xs image tokens
      return .bits width out next

def checkFile (path : String) : IO Unit := do
  let file ← IO.FS.Handle.mk path .read
  let mut state := Fixture.start
  let mut count := 0
  repeat
    let line ← file.getLine
    if line.isEmpty then break
    count := count + 1
    match advance state (line.trim.splitOn " ") with
    | .error err => throw (IO.userError s!"{path}:{count} {err}\n{line}")
    | .ok next => state := next
  if let .error err := finishCase state then throw (IO.userError s!"{path}:{count} {err}")
  IO.println s!"{path}: {count} structure records matched"

end StorageCheck

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected a storage trace")
  StorageCheck.checkFile file
