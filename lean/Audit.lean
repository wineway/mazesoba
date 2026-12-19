import Lean
import Mazesoba

/-! This module is run as a separate job after building the complete proof
library. The required roots prevent an omitted import from silently shrinking
the audit. Theorem checking itself uses the Lean kernel. -/

#print axioms Mazesoba.step_iff_legal
#print axioms Mazesoba.accepted_conserves
#print axioms Mazesoba.accepted_priority
#print axioms Mazesoba.restore_iff_valid
#print axioms Mazesoba.Words.widths_agree
#print axioms Mazesoba.checkpoint_history

-- Pin the public contracts as well as checking for the names below.
section
open Mazesoba Mazesoba.Words
variable {cfg a b : Config} {s : Book} {cs : List Command}

example (wf : WF cfg s) (c : Command) (out : Outcome) :
    step cfg s c = out ↔ Legal cfg s c out := step_iff_legal wf c out

example (wf : WF cfg s) (fits : ∀ c ∈ cs, Fits cfg c) :
    WF cfg (run cfg s cs).1 ∧ ∀ obs, History cfg s cs obs ↔ run cfg s cs = obs :=
  log_correct wf fits

example (snap : Snapshot) : (restore cfg empty snap).1 = .none ↔ ValidSnapshot cfg snap :=
  restore_iff_valid cfg snap

example (cap : a.capacity = b.capacity) (wa : WF a s) (wb : WF b s)
    (fa : ∀ c ∈ cs, Fits a c) (fb : ∀ c ∈ cs, Fits b c) :
    wRun (encodeBook a s) (cs.map (encodeCommand a)) =
      wRun (encodeBook b s) (cs.map (encodeCommand b)) := widths_agree cap wa wb fa fb

example (pre : List Command) (blocks : List (List Command)) (wf : WF cfg s)
    (fits : ∀ c ∈ pre ++ blocks.flatten, Fits cfg c) :
    let p := wRun (encodeBook cfg s) (pre.map (encodeCommand cfg))
    let checkpoint := restore cfg empty (capture cfg p.1)
    let q := runReady cfg checkpoint.2 blocks
    let joined := (q.1, p.2 ++ q.2)
    checkpoint = (.none, p.1) ∧ WF cfg joined.1 ∧
      resultCount joined.2 = (pre ++ blocks.flatten).length ∧
      (∀ obs, History cfg s (pre ++ blocks.flatten) obs ↔ joined = obs) ∧
      joined = wRun (encodeBook cfg s)
        ((pre ++ blocks.flatten).map (encodeCommand cfg)) :=
  checkpoint_history pre blocks wf fits

end

open Lean

run_cmd do
  let roots := #[
    ``Mazesoba.empty_wf, ``Mazesoba.flatten_group, ``Mazesoba.group_flatten,
    ``Mazesoba.group_canonical, ``Mazesoba.cancel_unknown, ``Mazesoba.cancel_reuse,
    ``Mazesoba.Example.five_commands, ``Mazesoba.enqueue_fifo, ``Mazesoba.sweep_prefix,
    ``Mazesoba.sweep_maximal, ``Mazesoba.sweep_remainder, ``Mazesoba.maker_prefix,
    ``Mazesoba.capacity_iff, ``Mazesoba.room_after_fill, ``Mazesoba.reject_atomic,
    ``Mazesoba.cancel_exact, ``Mazesoba.accepted_conserves, ``Mazesoba.accepted_priority,
    ``Mazesoba.step_wf, ``Mazesoba.step_iff_legal, ``Mazesoba.unique_step,
    ``Mazesoba.restore_iff_valid, ``Mazesoba.restore_capture,
    ``Mazesoba.restore_failure_unchanged, ``Mazesoba.restore_success,
    ``Mazesoba.log_correct, ``Mazesoba.every_prefix, ``Mazesoba.run_append,
    ``Mazesoba.restart_prefix, ``Mazesoba.prefetch_inert, ``Mazesoba.ready_partition,
    ``Mazesoba.exactly_one_result, ``Mazesoba.Words.decode_step,
    ``Mazesoba.Words.sweep_safe, ``Mazesoba.Words.capture_count_fits,
    ``Mazesoba.Words.remaining_le, ``Mazesoba.Words.decode_run, ``Mazesoba.Words.encoded_run,
    ``Mazesoba.Words.widths_agree, ``Mazesoba.Words.cross_width_restore,
    ``Mazesoba.checkpoint_history]
  let env ← getEnv
  for file in ← System.FilePath.walkDir "Mazesoba" do
    if file.extension != some "lean" then continue
    let mod := (String.intercalate "." (file.withExtension "").components).toName
    if (env.getModuleIdx? mod).isNone then throwError "module omitted from Mazesoba.lean: {mod}"
  for name in roots do
    unless (env.find? name).any (·.isTheorem) do
      throwError "missing theorem {name}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  for (name, info) in env.constants do
    let inLibrary := (env.getModuleIdxFor? name).any fun idx =>
      (`Mazesoba).isPrefixOf env.header.moduleNames[idx.toNat]!
    unless inLibrary || (`Mazesoba).isPrefixOf (privateToUserName name) do continue
    -- The compiler adds unsafe specializations of core list loops to the
    -- environment. These internal code generation artifacts cannot justify a proof.
    if info.isUnsafe && name.isInternal then continue
    if let .axiomInfo _ := info then throwError "undeclared assumption {name}"
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} depends on {ax}"
    if info.isTheorem then count := count + 1
  if count < roots.size then throwError "incomplete audit"
  logInfo m!"Checked {roots.size} required theorems and audited {count} theorem declarations"
