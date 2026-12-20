import Mazesoba.Storage.Hash

/-! Only prepared lanes are readable. A hint carries a prepared hash and,
for link resolution, the cancel ID. No lookup result crosses a command boundary. -/

namespace Mazesoba.Storage

inductive Hint where
  | group (hash : Nat)
  | order (hash : Nat)
  | links (id hash : Nat)
  deriving DecidableEq, Repr

inductive Work where
  | hint (op : Hint)
  | apply (c : Command) (hash : Nat)
  | fault
  deriving DecidableEq, Repr

inductive Prepared : List Work → List Command → Prop where
  | nil : Prepared [] []
  | hint {plan cs} (op) : Prepared plan cs → Prepared (.hint op :: plan) cs
  | apply {plan cs} (c) : Prepared plan cs → Prepared (.apply c (hashOf c) :: plan) (c :: cs)

theorem Prepared.append {a b : List Work} {xs ys : List Command} (left : Prepared a xs)
    (right : Prepared b ys) : Prepared (a ++ b) (xs ++ ys) := by
  induction left with
  | nil => exact right
  | hint op _ ih => exact .hint op ih
  | apply c _ ih => exact .apply _ ih

def direct (xs : List Command) := xs.map (fun c => Work.apply c (hashOf c))

theorem direct_ok (xs : List Command) : Prepared (direct xs) xs := by
  induction xs with
  | nil => exact .nil
  | cons c cs ih => exact .apply c ih

def hints (next : List Nat) : Nat → List Work
  | 0 => []
  | n+1 =>
    match next with
    | [] => [.fault]
    | hash :: rest => .hint (.group hash) :: hints rest n

theorem hints_ok (next : List Nat) : Prepared (hints next next.length) [] := by
  induction next with
  | nil => exact .nil
  | cons hash xs ih => exact .hint (.group hash) ih

def consume (xs : List Command) (current next : List Nat) (ahead : Nat) : List Work :=
  match xs, current with
  | [], _ => if ahead = 0 then [] else [.fault]
  | _ :: _, [] => [.fault]
  | c :: cs, h :: hs =>
    match ahead with
    | 0 => .apply c h :: consume cs hs next 0
    | k+1 =>
      match next with
      | [] => [.fault]
      | hint :: rest => .hint (.group hint) :: .apply c h :: consume cs hs rest k

theorem consume_ok (xs : List Command) (next : List Nat) (le : next.length ≤ xs.length) :
    Prepared (consume xs (xs.map hashOf) next next.length) xs := by
  induction xs generalizing next with
  | nil =>
    have nil : next = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero le)
    subst next
    exact .nil
  | cons c cs ih =>
    cases next with
    | nil => exact .apply c (ih [] (Nat.zero_le _))
    | cons h hs => exact .hint (.group h) (.apply c (ih hs (Nat.le_of_succ_le_succ le)))

def oneBlock (schedule : Schedule) (xs : List Command) (current next : List Nat) (ahead : Nat) :=
  match schedule with
  | .block => hints next ahead ++ consume xs current [] 0
  | .staggered | .twoStage | .threeStage => consume xs current next ahead

theorem block_ok (batch : Batch) (xs ys : List Command) (le : ys.length ≤ xs.length) :
    Prepared (oneBlock batch.schedule xs (prepare batch xs) (prepare batch ys) ys.length) xs := by
  rw [prepare_ok, prepare_ok, show ys.length = (ys.map hashOf).length from (List.length_map _).symm]
  cases batch.schedule with
  | block => exact (hints_ok _).append (consume_ok xs [] (Nat.zero_le _))
  | staggered | twoStage | threeStage => exact consume_ok _ _ (by rw [List.length_map]; exact le)

structure Buffers where
  left : List Nat
  right : List Nat
  current : Bool
  deriving Repr

def Buffers.active (b : Buffers) := if b.current then b.right else b.left

def Buffers.advance (b : Buffers) (prepared : List Nat) : Buffers :=
  if b.current then ⟨prepared, b.right, false⟩ else ⟨b.left, prepared, true⟩

theorem Buffers.swap (b : Buffers) (hashes : List Nat) :
    (b.advance hashes).active = hashes ∧ (b.advance hashes).current = !b.current ∧
      (if (b.advance hashes).current then (b.advance hashes).left else
        (b.advance hashes).right) = b.active := by
  cases h : b.current <;> simp [Buffers.advance, Buffers.active, h]

def blocks (batch : Batch) (buf : Buffers) (xs : List Command) : Nat → List Work
  | 0 => if xs.isEmpty then [] else [.fault]
  | n+1 =>
    if xs.isEmpty then [] else
    let current := xs.take 8
    let rest := xs.drop 8
    let next := rest.take 8
    let swapped := buf.advance (prepare batch next)
    oneBlock batch.schedule current buf.active swapped.active next.length ++
      blocks batch swapped rest n

theorem blocks_ok (batch : Batch) (buf : Buffers) (xs : List Command) (n : Nat)
    (le : xs.length ≤ 8*n) (live : buf.active = prepare batch (xs.take 8)) :
    Prepared (blocks batch buf xs n) xs := by
  induction n generalizing xs buf with
  | zero =>
    have nil : xs = [] := by simpa using le
    subst xs
    exact .nil
  | succ n ih =>
    by_cases empty : xs = []
    · subst xs; exact .nil
    rw [blocks, if_neg (by simpa using empty)]
    dsimp only
    rw [live, (buf.swap _).1]
    have ahead : ((xs.drop 8).take 8).length ≤ (xs.take 8).length := by simp; omega
    have bound : (xs.drop 8).length ≤ 8*n := by rw [List.length_drop]; omega
    have both := (block_ok batch _ _ ahead).append (ih _ _ bound (buf.swap _).1)
    rw [List.take_append_drop] at both
    exact both

/-- The offset belongs to the stage. Only future cancels trigger a node
or link probe, irrespective of what the current command will do. -/
inductive Stage where
  | group | order | links
  deriving DecidableEq, Repr

def Stage.offset : Stage → Nat
  | .group => 16
  | .order => 8
  | .links => 4

def Stage.request : Stage → Command → Option (Nat → Hint)
  | .group, _ => some Hint.group
  | .order, .cancel _ => some Hint.order
  | .links, .cancel id => some (Hint.links id)
  | _, .limit _ => none

def stageHint (stage : Stage) (xs : List Command) (hs : List Nat) : List Work :=
  match xs[stage.offset]?.bind stage.request with
  | none => []
  | some make =>
    match hs[stage.offset]? with
    | some h => [.hint (make h)]
    | none => [.fault]

theorem stageHint_ok (stage : Stage) (xs : List Command) :
    Prepared (stageHint stage xs (xs.map hashOf)) [] := by
  rw [stageHint, List.getElem?_map]
  cases xs[stage.offset]? with
  | none => exact .nil
  | some c =>
    cases stage <;> cases c <;> first | exact .nil | exact .hint _ .nil

/-- The live portions of the three buffers in current, next, far order.
Advance by one lane only for the current block. -/
def consumeStages (links : Bool) (xs : List Command) (hs : List Nat) : Nat → List Work
  | 0 => []
  | k+1 =>
    match xs, hs with
    | [], _ => []
    | _ :: _, [] => [.fault]
    | c :: cs, h :: rest =>
      stageHint .group xs hs ++ stageHint .order xs hs ++
        (if links then stageHint .links xs hs else []) ++ .apply c h :: consumeStages links cs rest k

theorem consumeStages_ok (links : Bool) (xs : List Command) (n : Nat) :
    Prepared (consumeStages links xs (xs.map hashOf) n) (xs.take n) := by
  induction n generalizing xs with
  | zero => rw [consumeStages, List.take_zero]; exact .nil
  | succ k ih =>
    cases xs with
    | nil => exact .nil
    | cons c cs =>
      have far := stageHint_ok .group (c :: cs)
      have near := stageHint_ok .order (c :: cs)
      have last : Prepared (if links then stageHint .links (c :: cs) ((c :: cs).map hashOf) else []) [] := by
        split
        · exact stageHint_ok _ _
        · exact .nil
      exact ((far.append near).append last).append (.apply c (ih cs))

def stagedBlocks (batch : Batch) (xs : List Command) (current next : List Nat) :
    Nat → List Work
  | 0 => if xs.isEmpty then [] else [.fault]
  | n+1 =>
    if xs.isEmpty then [] else
    let far := prepare batch ((xs.drop 16).take 8)
    consumeStages (batch.schedule == .threeStage) (xs.take 24) (current ++ next ++ far) 8 ++
      stagedBlocks batch (xs.drop 8) next far n

theorem stagedBlocks_ok (batch : Batch) (xs : List Command) (current next : List Nat) (n : Nat)
    (le : xs.length ≤ 8*n) (first : current = prepare batch (xs.take 8))
    (second : next = prepare batch ((xs.drop 8).take 8)) :
    Prepared (stagedBlocks batch xs current next n) xs := by
  induction n generalizing xs current next with
  | zero =>
    have nil : xs = [] := by simpa using le
    subst xs
    exact .nil
  | succ n ih =>
    by_cases empty : xs = []
    · subst xs; exact .nil
    rw [stagedBlocks, if_neg (by simpa using empty)]
    dsimp only
    have window : current ++ next ++ prepare batch ((xs.drop 16).take 8) =
        (xs.take 24).map hashOf := by
      rw [first, second, prepare_ok, prepare_ok, prepare_ok, ← List.map_append,
        ← List.map_append, ← List.take_add, ← List.take_add]
    have step := consumeStages_ok (batch.schedule == .threeStage) (xs.take 24) 8
    rw [List.take_take, ← window] at step
    have rest := ih (xs.drop 8) next (prepare batch ((xs.drop 16).take 8))
      (by rw [List.length_drop]; omega) second (by rw [List.drop_drop])
    have both := step.append rest
    rw [show min 8 24 = 8 from rfl, List.take_append_drop] at both
    exact both

/-- A build without the builtin takes the two-buffer path and emits no
addresses. Dropping hints still exposes any missing lanes as faults. -/
def withoutHints : List Work → List Work
  | [] => []
  | .hint _ :: rest => withoutHints rest
  | .fault :: rest => .fault :: withoutHints rest
  | .apply c h :: rest => .apply c h :: withoutHints rest

theorem Prepared.withoutHints_eq {tasks : List Work} {cs : List Command} (well : Prepared tasks cs) :
    withoutHints tasks = direct cs := by
  induction well with
  | nil => rfl
  | hint _ _ ih => exact ih
  | apply _ _ ih => rw [withoutHints, ih]; rfl

def plan (batch : Batch) (xs : List Command) : List Work :=
  if xs.length < 8 then direct xs
  else if batch.prefetchSupported && batch.schedule.staged && 32 ≤ xs.length then
    let next := prepare batch ((xs.drop 8).take 8)
    hints next next.length ++
      stagedBlocks batch xs (prepare batch (xs.take 8)) next ((xs.length + 7) / 8)
  else
    let ordinary := blocks batch ⟨prepare batch (xs.take 8), [], false⟩ xs ((xs.length + 7) / 8)
    if batch.prefetchSupported then ordinary else withoutHints ordinary

theorem unsupported_plan (batch : Batch) (xs : List Command)
    (off : batch.prefetchSupported = false) : plan batch xs = direct xs := by
  simp only [plan, off, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · exact (blocks_ok batch _ xs _ (by omega) rfl).withoutHints_eq

theorem plan_ok (batch : Batch) (xs : List Command) : Prepared (plan batch xs) xs := by
  cases supported : batch.prefetchSupported with
  | false => rw [unsupported_plan batch xs supported]; exact direct_ok xs
  | true =>
    unfold plan
    split
    · exact direct_ok xs
    split
    · exact (hints_ok _).append (stagedBlocks_ok batch xs _ _ _ (by omega) rfl rfl)
    · exact blocks_ok batch _ xs _ (by omega) rfl

end Mazesoba.Storage
