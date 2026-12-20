import Mazesoba.Storage.WindowLifecycle
import Mazesoba.Trace

/-! Replay C++ manual index movements and adaptive command boundaries.
The oracle scans prices. It never asks a C++ tree for a movement candidate. -/

open Mazesoba Mazesoba.Storage Mazesoba.Storage.Sliding

namespace WindowCheck

abbrev Check := Except String

def number (token : String) : Check Nat :=
  match token.toNat? with
  | some n => pure n
  | none => throw s!"invalid integer {token}"

inductive State where
  | empty
  | manual (maxKey : Nat) (frame : Frame) (a : Locations) (bids asks : Rows)
  | adaptive (cfg : Config) (p : Policy) (opts : Settings) (book : Book)
      (model : Tracked p cfg.priceWidth) (expected : Frame × Control)

def limit (bits : String) : Check Nat := do
  unless bits == "64" || bits == "128" do throw "invalid key width"
  return 2^(← number bits) - 1

def advance (state : State) (line : String) : Check State := do
  let (input, actual) ← match line.splitOn "|" with
    | [input] => pure (input, "")
    | [input, actual] => pure (input, actual)
    | _ => throw "malformed window trace"
  let fields := input.splitOn " "
  unless fields.head? = some "C" || actual.isEmpty do throw "unexpected trailing observation"
  match state, fields with
  | _, "W" :: bits :: width :: start :: split :: rest =>
    let f : Frame := ⟨← number start, ← number width, 0⟩
    let keys ← rest.mapM number
    let rows := keys.zipIdx.map (fun x => Row.mk x.1 x.2)
    let pivot ← number split
    let top ← limit bits
    unless pivot ≤ keys.length && decide (keys.Pairwise (· < ·)) &&
        keys.all (fun k => 0 < k && k ≤ top) && f.width ≤ sentinel &&
        f.start + (f.width - 1) ≤ top do throw "invalid starting window"
    return .manual top f f.route (rows.take pivot) (rows.drop pivot)
  | .manual top f a bids asks, "M" :: target :: start :: head :: arrived :: entered :: left ::
      error :: bid :: ask :: ids =>
    let goal ← number target
    let keys := Rows.keys (bids ++ asks)
    unless goal ≤ top do throw "target exceeds key width"
    let m := manual top f goal keys
    let next := m.next
    let out := relocate f next a
    unless next.start == (← number start) && next.head == (← number head) &&
        m.reached.toNat == (← number arrived) &&
        m.invalid.toNat == (← number error) do throw "window movement mismatch"
    unless m.entered == (← number entered) && m.left == (← number left) do
      throw "window crossing mismatch"
    let some buys := read next out bids .buy | throw "missing bid level"
    let some sells := read next out asks .sell | throw "missing ask level"
    unless (buys.head?.map Row.slot).getD sentinel == (← number bid) &&
        (sells.head?.map Row.slot).getD sentinel == (← number ask) &&
        (buys ++ sells).map Row.slot == (← ids.mapM number) do throw "window order mismatch"
    return .manual top next out bids asks
  | _, ["A", bits, width, start, interval, confirmations] =>
    let cfg ← Oracle.parse Oracle.config ["2", "3", bits, "64", "16"]
    let p : Policy := {start := ← number start, width := ← number width}
    let opts : Settings := ⟨← number interval, ← number confirmations⟩
    unless p.width ≤ sentinel && p.start + (p.width - 1) ≤ (← limit bits) &&
        opts.interval > 0 && opts.confirmations > 0 do throw "invalid tracking settings"
    let model := beginTracking (Impl.init p cfg) opts
    return .adaptive cfg p opts empty model (initial p, {})
  | .adaptive cfg p opts book model expected, "C" :: start :: target :: raw =>
    let cmd ← Oracle.parse (Oracle.command cfg) raw
    let out := Mazesoba.step cfg book cmd
    let id := commandId cmd
    let word := Words.wStep (Words.encodeBook cfg book) (Words.encodeCommand cfg cmd)
    unless word.decode = out do throw "window bounded execution mismatch"
    let reply := dispatchTracked cfg opts model (direct [cmd])
    let some next := reply.answer | throw "window storage fault"
    unless reply.events = out.events do throw "window storage event mismatch"
    Oracle.checkStorage cfg out.book next.book [id]
    let logical := reference cfg opts book expected [cmd]
    unless next.state opts == logical do throw "window compact tracker mismatch"
    let pending ← if target == "-" then pure none else some <$> number target
    unless logical.1.start == (← number start) && logical.2.target == pending do
      throw "window tracking mismatch"
    let observation := Oracle.showEvents out.events ++ Oracle.observe out.book [id]
    unless actual == observation do throw "window observation mismatch"
    return .adaptive cfg p opts out.book next logical
  | _, _ => throw "invalid window record"

def checkFile (path : String) : IO Unit := do
  let file ← IO.FS.Handle.mk path .read
  let mut state := State.empty
  let mut count := 0
  repeat
    let line ← file.getLine
    if line.isEmpty then break
    count := count + 1
    match advance state line.trim with
    | .error e => throw (IO.userError s!"{path}:{count} {e}\n{line}")
    | .ok next => state := next
  IO.println s!"{path}: {count} window records matched"

end WindowCheck

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a window trace")
  WindowCheck.checkFile path
