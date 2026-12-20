import Mazesoba.Storage.Schedule

/-! Compare the staged planner with a command-by-command specification
that has no buffers. Erasing hints alone would not detect a wrong offset,
a skipped stage or the wrong cancel ID. -/

namespace Mazesoba.Storage.Staged

def groupAt : Option Command → List Work
  | none => []
  | some c => [.hint (.group (hashOf c))]

def orderAt : Option Command → List Work
  | some (.cancel id) => [.hint (.order (mixId id))]
  | _ => []

def linksAt : Option Command → List Work
  | some (.cancel id) => [.hint (.links id (mixId id))]
  | _ => []

def timeline (links : Bool) : List Command → List Work
  | [] => []
  | c :: cs =>
    let xs := c :: cs
    groupAt xs[16]? ++ orderAt xs[8]? ++ (if links then linksAt xs[4]? else []) ++
      .apply c (hashOf c) :: timeline links cs

private def expected : Stage → Option Command → List Work
  | .group => groupAt
  | .order => orderAt
  | .links => linksAt

private theorem offset_exact (stage : Stage) (xs : List Command) :
    stageHint stage xs (xs.map hashOf) = expected stage xs[stage.offset]? := by
  rw [stageHint, List.getElem?_map]
  cases xs[stage.offset]? with
  | none => cases stage <;> rfl
  | some c => cases stage <;> cases c <;> rfl

theorem window_exact (links : Bool) (xs : List Command) (k : Nat) :
    let win := xs.take (k+16)
    consumeStages links win (win.map hashOf) k ++ timeline links (xs.drop k) =
      timeline links xs := by
  induction k generalizing xs with
  | zero => simp [consumeStages]
  | succ k ih =>
    cases xs with
    | nil => simp [consumeStages, timeline]
    | cons c cs =>
      dsimp only
      rw [show k+1+16 = k+16+1 by omega, List.take_succ_cons, List.map_cons,
          consumeStages, List.drop_succ_cons, timeline]
      have offset (stage : Stage) :
          stageHint stage (c :: cs.take (k+16)) (hashOf c :: (cs.take (k+16)).map hashOf) =
            expected stage (c :: cs)[stage.offset]? := by
        have h : stage.offset ≤ 16 := by cases stage <;> decide
        rw [← List.map_cons, ← List.take_succ_cons, offset_exact,
            List.getElem?_take_of_lt (by omega)]
      simp only [offset, List.append_assoc, List.cons_append]
      dsimp only at ih
      rw [ih]
      rfl

theorem rotation_exact (batch : Batch) (xs : List Command) (n : Nat)
    (le : xs.length ≤ 8*n) :
    stagedBlocks batch xs (prepare batch (xs.take 8)) (prepare batch ((xs.drop 8).take 8)) n =
      timeline (batch.schedule == .threeStage) xs := by
  induction n generalizing xs with
  | zero =>
    have e : xs = [] := by simpa using le
    subst xs
    rfl
  | succ n ih =>
    by_cases empty : xs = []
    · subst xs; rfl
    rw [stagedBlocks, if_neg (by simpa using empty)]
    dsimp only
    have rest := ih (xs.drop 8) (by rw [List.length_drop]; omega)
    rw [List.drop_drop] at rest
    have window : prepare batch (xs.take 8) ++ prepare batch ((xs.drop 8).take 8) ++
        prepare batch ((xs.drop 16).take 8) = (xs.take 24).map hashOf := by
      rw [prepare_ok, prepare_ok, prepare_ok, ← List.map_append, ← List.map_append,
        ← List.take_add, ← List.take_add]
    rw [rest, window]
    exact window_exact _ _ 8

private theorem warm_exact (hs : List Nat) :
    hints hs hs.length = hs.map (fun h => Work.hint (.group h)) := by
  induction hs with
  | nil => rfl
  | cons h hs ih => rw [List.length_cons, hints, ih, List.map_cons]

theorem plan_exact (batch : Batch) (xs : List Command)
    (on : batch.prefetchSupported) (staged : batch.schedule.staged) (large : 32 ≤ xs.length) :
    plan batch xs =
      ((xs.drop 8).take 8).map (fun c => Work.hint (.group (hashOf c))) ++
        timeline (batch.schedule == .threeStage) xs := by
  unfold plan
  rw [if_neg (by omega), if_pos (by simp [on, staged, large])]
  dsimp only
  rw [rotation_exact _ _ _ (by omega), warm_exact, prepare_ok, List.map_map]
  rfl

end Mazesoba.Storage.Staged
