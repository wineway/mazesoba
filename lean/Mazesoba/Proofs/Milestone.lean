import Mazesoba.Proofs.Conservation
import Mazesoba.Proofs.Widths

namespace Mazesoba

open Words

/-- A committed prefix executed on bounded integers, a logical checkpoint,
and any partition of its suffix give the unique legal history of the
complete input. No assumption is made that individual commands succeed. -/
theorem checkpoint_history {cfg : Config} {s : Book}
    (pre : List Command) (blocks : List (List Command))
    (wf : WF cfg s) (fits : ∀ c ∈ pre ++ blocks.flatten, Fits cfg c) :
    let p := wRun (encodeBook cfg s) (pre.map (encodeCommand cfg))
    let checkpoint := restore cfg empty (capture cfg p.1)
    let q := runReady cfg checkpoint.2 blocks
    let joined := (q.1, p.2 ++ q.2)
    checkpoint = (.none, p.1) ∧ WF cfg joined.1 ∧
      resultCount joined.2 = (pre ++ blocks.flatten).length ∧
      (∀ obs, History cfg s (pre ++ blocks.flatten) obs ↔ joined = obs) ∧
      joined = wRun (encodeBook cfg s)
        ((pre ++ blocks.flatten).map (encodeCommand cfg)) := by
  have preFits : ∀ c ∈ pre, Fits cfg c := fun c h => fits c (List.mem_append_left _ h)
  have restart := restart_prefix wf preFits blocks.flatten
  have correct := log_correct wf fits
  simp only [encoded_run wf preFits, encoded_run wf fits, ready_partition]
  have count := exactly_one_result cfg s (pre ++ blocks.flatten)
  rw [restart.2] at correct count
  exact ⟨restart.1, correct.1, count, correct.2, restart.2.symm⟩

end Mazesoba
