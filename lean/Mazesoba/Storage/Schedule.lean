import Mazesoba.Storage.Hash

/-! Only prepared lanes are readable. A task records the hash passed to
the current book, never a slot, a bucket, or a previous lookup result. -/

namespace Mazesoba.Storage

inductive Work where
  | hint (hash : Nat)
  | apply (c : Command) (hash : Nat)
  | fault
  deriving DecidableEq, Repr

inductive Prepared : List Work → List Command → Prop where
  | nil : Prepared [] []
  | hint {plan cs} (hash) : Prepared plan cs → Prepared (.hint hash :: plan) cs
  | apply {plan cs} (c) : Prepared plan cs → Prepared (.apply c (hashOf c) :: plan) (c :: cs)

theorem Prepared.append {a b : List Work} {xs ys : List Command} (left : Prepared a xs)
    (right : Prepared b ys) : Prepared (a ++ b) (xs ++ ys) := by
  induction left with
  | nil => exact right
  | hint hash _ ih => exact .hint _ ih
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
    | hash :: rest => .hint hash :: hints rest n

theorem hints_ok (next : List Nat) : Prepared (hints next next.length) [] := by
  induction next with
  | nil => exact .nil
  | cons hash xs ih => exact .hint hash ih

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
      | hint :: rest => .hint hint :: .apply c h :: consume cs hs rest k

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
    | cons h hs => exact .hint h (.apply c (ih hs (Nat.le_of_succ_le_succ le)))

def oneBlock (schedule : Schedule) (xs : List Command) (current next : List Nat) (ahead : Nat) :=
  match schedule with
  | .block => hints next ahead ++ consume xs current [] 0
  | .staggered => consume xs current next ahead

theorem block_ok (batch : Batch) (xs ys : List Command) (le : ys.length ≤ xs.length) :
    Prepared (oneBlock batch.schedule xs (prepare batch xs) (prepare batch ys) ys.length) xs := by
  rw [prepare_ok, prepare_ok, show ys.length = (ys.map hashOf).length from (List.length_map _).symm]
  cases batch.schedule with
  | block => exact (hints_ok _).append (consume_ok xs [] (Nat.zero_le _))
  | staggered => exact consume_ok _ _ (by rw [List.length_map]; exact le)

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

def plan (batch : Batch) (xs : List Command) : List Work :=
  if xs.length < 8 then direct xs
  else blocks batch ⟨prepare batch (xs.take 8), [], false⟩ xs ((xs.length + 7) / 8)

theorem plan_ok (batch : Batch) (xs : List Command) : Prepared (plan batch xs) xs := by
  unfold plan
  split
  · exact direct_ok xs
  · exact blocks_ok batch _ xs _ (by omega) rfl

end Mazesoba.Storage
