import Mazesoba.Storage.History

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

/-- Trace files carry logical metadata only. Pick a deterministic storage
layout for each case. Random checkpoint targets change window and ID index. -/
def layout (cfg : Config) (restoring : Bool) : Storage.Policy :=
  let maximum := 2^cfg.priceWidth.bits - 1
  if cfg.pricePrecision = 0 && cfg.capacity = 2 then
    {start := 2, width := 1}
  else if cfg.pricePrecision = cfg.priceWidth.digits then
    {start := maximum, width := 1}
  else if cfg.capacity ∈ [2, 8, 64] then
    {hybrid := false, kind := .btree, ids := .grouped .homeLane, search := .avx512, masked := true}
  else
    let center := if cfg.capacity ∈ [13, 257] then maximum / 2 else 1000
    if restoring then
      {start := center, width := 1, ids := .grouped .bucket, search := .avx512,
       masked := true, split := true}
    else {start := center - 64, width := 129}

structure Session where
  cfg : Config
  policy : Storage.Policy
  book : Book
  model : Storage.Impl policy cfg.priceWidth

def beginCase (cfg : Config) (restoring : Bool) : Session :=
  let p := layout cfg restoring
  ⟨cfg, p, empty, .init p cfg.priceWidth⟩

def checked (s : Session) (next : Book) (out : Storage.Impl s.policy s.cfg.priceWidth)
    (ids : List Nat) : Except String Session := do
  unless out.arena.pool.size = out.nodeCount && out.arena.live.length = out.nodeCount do
    throw "storage arena size mismatch"
  let layout := Storage.Arena.layout out.trees out.arena.live
  unless layout.flatMap Storage.Arena.Placement.slots = out.arena.live &&
      layout.all (fun a => a.leaves.map Prod.fst == a.tree.chain.names) do
    throw "node placement mismatch"
  unless Storage.Impl.snapshot s.cfg out = some (capture s.cfg next) do
    throw "storage capture or queue walk mismatch"
  for side in [Side.buy, Side.sell] do
    let a := out.lane side
    unless out.best side = next.best side do throw "cached best price mismatch"
    for direction in [Side.buy, Side.sell] do
      unless a.index.readBest direction = some (Storage.Rows.top direction a.index.rows) do
        throw "storage endpoint mismatch"
  for id in ids do
    unless Storage.Impl.find s.cfg out id = some (next.find id) do throw "storage ID lookup mismatch"
  return {s with book := next, model := out}

def evaluate (s : Session) (tokens : List String) : Except String (Session × String) := do
  let cfg := s.cfg
  match tokens with
  | "S" :: fields =>
    let snap ← parse (snapshot cfg) fields
    let (err, next) := restore cfg s.book snap
    let some (code, out) := Storage.restore cfg s.model snap | throw "storage restore fault"
    unless code = err do throw "storage restore error precedence mismatch"
    return (← checked s next out [], s!" E {errorCode err}" ++ observe next)
  | "A" :: fields =>
    let cmds ← parse (rest (command cfg)) fields
    let (next, events) := run cfg s.book cmds
    let words := Words.wRun (Words.encodeBook cfg s.book) (cmds.map (Words.encodeCommand cfg))
    unless words = (next, events) do throw "bounded ready-span mismatch"
    let mut result := s
    for mode in [Storage.HashMode.scalar, .simd] do
      for target in [Storage.Target.scalar, .neon, .avx2, .avx512] do
        for schedule in [Storage.Schedule.block, .staggered] do
          let report := Storage.applyReady cfg s.model ⟨mode, target, schedule⟩ cmds
          let some out := report.answer | throw "storage ready-span fault"
          unless report.events = events do throw "storage ready-span event mismatch"
          result ← checked s next out (cmds.map Storage.commandId)
    return (result, showEvents events ++ observe next)
  | _ =>
    let cmd ← parse (command cfg) tokens
    let id := Storage.commandId cmd
    let ids := if cfg.capacity = 2 then [0, 1, 2] else [id]
    let out := step cfg s.book cmd
    let word := Words.wStep (Words.encodeBook cfg s.book) (Words.encodeCommand cfg cmd)
    unless word.decode = out do throw "bounded single-step mismatch"
    let reply := Storage.exec cfg s.model cmd
    let some (model, result) := reply.answer | throw "storage execution fault"
    unless reply.trades = out.trades && result = out.result do throw "storage reply mismatch"
    return (← checked s out.book model ids, showEvents out.events ++ observe out.book ids)

def checkFile (path : String) : IO Unit := do
  let file ← IO.FS.Handle.mk path .read
  let mut cfg : Option Config := none
  let mut session : Option Session := none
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
        session := none
    | [input, expected] =>
      let some c := cfg | throw (bad "missing configuration")
      let s := session.getD (beginCase c (input.startsWith "S "))
      match evaluate s (input.splitOn " ") with
      | .error err => throw (bad err)
      | .ok (next, actual) =>
        unless expected == actual do
          throw (bad s!"{input}\nC++ {expected}\nLean {actual}")
        session := some next
        checked := checked + 1
    | _ => throw (bad "malformed fixture")
  if checked = 0 then throw (IO.userError "no comparisons")
  IO.println s!"{path}: {checked} observations matched"

end Oracle

def main (paths : List String) : IO Unit := do
  if paths.isEmpty then throw (IO.userError "expected one or more fixture paths")
  for path in paths do Oracle.checkFile path
