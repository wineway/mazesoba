import Mazesoba.Trace

/-! Streaming reader for the public C++ fixtures. -/

open Mazesoba

namespace Oracle

/-- Trace files carry logical metadata only. Pick a deterministic storage
layout for each case. Random checkpoint targets change the window, ID index
and order storage. -/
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
       masked := true, split := true, storage := .shared 0}
    else {start := center - 64, width := 129}

structure Session where
  cfg : Config
  policy : Storage.Policy
  book : Book
  model : Storage.Impl policy cfg.priceWidth

def beginCase (cfg : Config) (restoring : Bool) : Session :=
  let p := layout cfg restoring
  ⟨cfg, p, empty, .init p cfg⟩

def checked (s : Session) (next : Book) (out : Storage.Impl s.policy s.cfg.priceWidth)
    (ids : List Nat) : Except String Session := do
  checkStorage s.cfg next out ids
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
        for schedule in [Storage.Schedule.block, .staggered, .twoStage, .threeStage] do
          let batch : Storage.Batch := {mode, target, schedule}
          if !batch.allowed s.policy.ids then continue
          let some execution := Storage.readyTrace cfg s.model batch cmds | throw "invalid batch"
          let report := execution.report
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
