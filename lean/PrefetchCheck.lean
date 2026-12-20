import Mazesoba.Trace

/-! Check the real targets passed to the C++ prefetch builtin. A dot
closes one command, including commands with no prefetch. -/

open Mazesoba Mazesoba.Storage

namespace PrefetchCheck

def cfg := defaultCfg 48

def addresses (trace : List Access) : String := Id.run do
  let mut out := ""
  for entry in trace do
    match entry with
    | .apply _ _ => out := out ++ " ."
    | .hint _ targets =>
      for addr in targets do
        match addr with
        | .group i => out := out ++ s!" G{i}"
        | .order i => out := out ++ s!" O{i}"
        | .level i => out := out ++ s!" L{i}"
  return out

def check (line : String) : Except String Unit := do
  let [header, actual, input, observed] := line.splitOn "|" | throw "invalid prefetch trace"
  let ["P", hash, kind, shared, supported, lanes] := header.splitOn " " | throw "invalid header"
  unless [hash, shared, supported].all (fun x => x == "0" || x == "1") do throw "invalid flag"
  let schedule ← match kind with
    | "0" => pure Schedule.block
    | "1" => pure Schedule.staggered
    | "2" => pure Schedule.twoStage
    | "3" => pure Schedule.threeStage
    | _ => throw "invalid schedule"
  let target ← match lanes with
    | "1" => pure Target.scalar
    | "2" => pure Target.neon
    | "4" => pure Target.avx2
    | "8" => pure Target.avx512
    | _ => throw "invalid hash width"
  let mode := if hash == "1" then HashMode.simd else .scalar
  let batch : Batch := {mode, target, schedule, prefetchSupported := supported == "1"}
  let p : Policy := {ids := .grouped .bucket, storage := if shared == "1" then .shared 0 else .flat}
  let "A" :: fields := input.splitOn " " | throw "missing commands"
  let cmds ← Oracle.parse (Oracle.rest (Oracle.command cfg)) fields
  let some result := readyTrace cfg (.init p cfg) batch cmds | throw "invalid batch"
  let some book := result.report.answer | throw "dispatch fault"
  let expected := addresses result.trace
  unless actual == expected do
    let cpp := actual.splitOn " ."
    let lean := expected.splitOn " ."
    for i in [:max cpp.length lean.length] do
      if cpp[i]? != lean[i]? then
        throw s!"prefetch mismatch at command {i}, C++ {cpp[i]?}, Lean {lean[i]?}"
    throw "prefetch mismatch"
  let (logical, events) := run cfg empty cmds
  unless result.report.events == events &&
      observed == Oracle.showEvents events ++ Oracle.observe logical do
    throw "prefetch callback or book mismatch"
  Oracle.checkStorage cfg logical book []

end PrefetchCheck

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected prefetch trace path")
  let file ← IO.FS.Handle.mk path .read
  let mut n := 0
  repeat
    let line ← file.getLine
    if line.isEmpty then break
    n := n+1
    if let .error msg := PrefetchCheck.check line.trim then
      throw (IO.userError s!"{path}:{n} {msg}")
  if n = 0 then throw (IO.userError "no prefetch spans")
  IO.println s!"{path}: {n} prefetch spans matched"
