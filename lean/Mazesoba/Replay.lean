import Mazesoba.Step
import Mazesoba.Snapshot

namespace Mazesoba

abbrev Execution := Book × List Event

def run (cfg : Config) (s : Book) : List Command → Execution
  | [] => (s, [])
  | c :: cs =>
    let out := step cfg s c
    let tail := run cfg out.book cs
    (tail.1, out.events ++ tail.2)

def runReady (cfg : Config) (s : Book) : List (List Command) → Execution
  | [] => (s, [])
  | block :: blocks =>
    let first := run cfg s block
    let tail := runReady cfg first.1 blocks
    (tail.1, first.2 ++ tail.2)

inductive Action where
  | hint (id : Nat)
  | apply (c : Command)

def withoutHints (actions : List Action) : List Command :=
  actions.filterMap fun a => match a with
    | .hint _ => none
    | .apply c => some c

def runHints (cfg : Config) (s : Book) : List Action → Execution
  | [] => (s, [])
  | .hint _ :: rest => runHints cfg s rest
  | .apply c :: rest =>
    let out := step cfg s c
    let tail := runHints cfg out.book rest
    (tail.1, out.events ++ tail.2)

end Mazesoba
