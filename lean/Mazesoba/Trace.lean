import Mazesoba.Storage.History

/-! Shared test-only protocol for logical and moving-window fixtures. -/

open Mazesoba

namespace Oracle

abbrev Parser := StateT (List String) (Except String)

def token : Parser String := do
  let x :: xs ← get | throw "missing field"
  set xs
  return x

def unsigned (bits : Nat) : Parser Nat := do
  let str ← token
  let some n := str.toNat? | throw s!"invalid integer {str}"
  unless n < 2^bits do throw s!"integer exceeds {bits} bits"
  return n

def width : Parser Width := do
  match ← token with
  | "64" => return .w64
  | "128" => return .w128
  | _ => throw "unsupported width"

def config : Parser Config := do
  let cfg : Config := ⟨← unsigned 8, ← unsigned 8, ← width, ← width, ← unsigned 32⟩
  unless CfgOK cfg do throw "invalid configuration"
  return cfg

def entry (cfg : Config) : Parser Entry := do
  let id ← unsigned 64
  let side ← unsigned 8
  let p ← unsigned cfg.priceWidth.bits
  let q ← unsigned cfg.qtyWidth.bits
  return ⟨side.toUInt8, ⟨id, ⟨p⟩, ⟨q⟩⟩⟩

def command (cfg : Config) : Parser Command := do
  match ← token with
  | "L" => return .limit (← entry cfg)
  | "C" => return .cancel (← unsigned 64)
  | _ => throw "unknown command"

def rest {α : Type} (p : Parser α) : Parser (List α) := do
  let mut xs := []
  for _ in [: (← get).length] do
    if (← get).isEmpty then break
    xs := (← p) :: xs
  return xs.reverse

def snapshot (cfg : Config) : Parser Snapshot := do
  let h : Header := ⟨← unsigned 32, ← unsigned 8, ← unsigned 8, ← unsigned 8, ← unsigned 8,
    ← unsigned 32, ← unsigned 32⟩
  return ⟨h, ← rest (entry cfg)⟩

def parse {α : Type} (p : Parser α) (tokens : List String) : Except String α := do
  let (x, []) ← p.run tokens | throw "trailing input"
  return x

def status : Status → Nat
  | .accepted => 0
  | .cancelled => 1
  | .invalid_side => 2
  | .invalid_price => 3
  | .invalid_quantity => 4
  | .duplicate_id => 5
  | .unknown_id => 6
  | .capacity_exceeded => 7

def errorCode : SnapshotError → Nat
  | .none => 0
  | .not_empty => 1
  | .incompatible => 2
  | .invalid_count => 3
  | .invalid_order => 4
  | .duplicate_id => 5
  | .invalid_ordering => 6
  | .crossed_book => 7

def showEntry (e : Entry) : String :=
  s!" {e.order.id} {e.side} {e.order.price.val} {e.order.qty.val}"

def showEvents (es : List Event) : String := Id.run do
  let mut out := ""
  for e in es do
    match e with
    | .trade t => out := out ++ s!" T {t.maker} {t.taker} {t.price.val} {t.amount.val}"
    | .result r =>
      out := out ++ s!" R {status r.code} {r.filled.val} {r.remaining.val}"
  return out

def observe (s : Book) (ids : List Nat := []) : String := Id.run do
  let bid := (s.best .buy).getD ⟨0⟩
  let ask := (s.best .sell).getD ⟨0⟩
  let mut out := s!" B {s.size} {bid.val} {ask.val}"
  for e in s.entries do out := out ++ showEntry e
  for id in ids do
    out := out ++ s!" F {id}"
    if let some e := s.find id then out := out ++ showEntry e
  return out

def checkStorage {p : Storage.Policy} (cfg : Config) (next : Book)
    (out : Storage.Impl p cfg.priceWidth) (ids : List Nat) : Except String Unit := do
  unless out.arena.pool.size = out.nodeCount && out.arena.live.length = out.nodeCount do
    throw "storage arena size mismatch"
  let layout := Storage.Arena.layout out.trees out.arena.live
  unless layout.flatMap Storage.Arena.Placement.slots = out.arena.live &&
      layout.all (fun a => a.leaves.map Prod.fst == a.tree.chain.names) do
    throw "node placement mismatch"
  unless Storage.Impl.snapshot cfg out = some (capture cfg next) do
    throw "storage capture or queue walk mismatch"
  for side in [Side.buy, Side.sell] do
    let a := out.lane side
    unless out.best side = next.best side do throw "cached best price mismatch"
    for direction in [Side.buy, Side.sell] do
      unless a.index.readBest direction = some (Storage.Rows.top direction a.index.rows) do
        throw "storage endpoint mismatch"
  for id in ids do
    unless Storage.Impl.find cfg out id = some (next.find id) do throw "storage ID lookup mismatch"

end Oracle
