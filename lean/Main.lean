import Mazesoba.Bounded

/-! Streaming, test-only reader for the C++ fixtures. No arithmetic uses floating point. -/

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

def evaluate (cfg : Config) (s : Book) (tokens : List String) :
    Except String (Book × String) := do
  match tokens with
  | "S" :: fields =>
    let (err, next) := restore cfg s (← parse (snapshot cfg) fields)
    return (next, s!" E {errorCode err}" ++ observe next)
  | "A" :: fields =>
    let cmds ← parse (rest (command cfg)) fields
    let (next, events) := run cfg s cmds
    let words := Words.wRun (Words.encodeBook cfg s) (cmds.map (Words.encodeCommand cfg))
    unless words = (next, events) do throw "bounded ready-span mismatch"
    return (next, showEvents events ++ observe next)
  | _ =>
    let cmd ← parse (command cfg) tokens
    let id := match cmd with
      | .limit e => e.order.id
      | .cancel id => id
    let ids := if cfg.capacity = 2 then [0, 1, 2] else [id]
    let out := step cfg s cmd
    let word := Words.wStep (Words.encodeBook cfg s) (Words.encodeCommand cfg cmd)
    unless word.decode = out do throw "bounded single-step mismatch"
    return (out.book, showEvents out.events ++ observe out.book ids)

def checkFile (path : String) : IO Unit := do
  let file ← IO.FS.Handle.mk path .read
  let mut cfg : Option Config := none
  let mut s := empty
  let mut lineNo := 0
  let mut start := 0
  let mut checked := 0
  repeat
    let line ← file.getLine
    if line.isEmpty then break
    lineNo := lineNo + 1
    let parts := line.trim.splitOn "|"
    let bad := fun msg => IO.userError s!"{path}:{lineNo} (case starts at {start}) {msg}"
    match parts with
    | [input] =>
      let "V1" :: fields := input.splitOn " " | throw (bad "expected V1")
      match parse config fields with
      | .error err => throw (bad err)
      | .ok c =>
        cfg := some c
        start := lineNo
        s := empty
    | [input, expected] =>
      let some c := cfg | throw (bad "missing configuration")
      match evaluate c s (input.splitOn " ") with
      | .error err => throw (bad err)
      | .ok (next, actual) =>
        unless expected == actual do
          throw (bad s!"{input}\nC++ {expected}\nLean {actual}")
        s := next
        checked := checked + 1
    | _ => throw (bad "malformed fixture")
  if checked = 0 then throw (IO.userError "no comparisons")
  IO.println s!"{path}: {checked} observations matched"

end Oracle

def main (paths : List String) : IO Unit := do
  if paths.isEmpty then throw (IO.userError "expected one or more fixture paths")
  for path in paths do Oracle.checkFile path
