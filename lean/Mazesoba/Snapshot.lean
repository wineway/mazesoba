import Mazesoba.Book

/-! Version 1 logical snapshots. Validation stops at the first offending entry. -/

namespace Mazesoba

structure Header where
  version : Nat
  pricePrecision : Nat
  qtyPrecision : Nat
  priceBits : Nat
  qtyBits : Nat
  capacity : Nat
  count : Nat
  deriving DecidableEq, Repr

def header (cfg : Config) (count : Nat) : Header :=
  ⟨1, cfg.pricePrecision, cfg.qtyPrecision, cfg.priceWidth.bits, cfg.qtyWidth.bits,
    cfg.capacity, count⟩

structure Snapshot where
  meta : Header
  entries : List Entry
  deriving DecidableEq, Repr

inductive SnapshotError where
  | none | not_empty | incompatible | invalid_count | invalid_order
  | duplicate_id | invalid_ordering | crossed_book
  deriving DecidableEq, Repr

def capture (cfg : Config) (s : Book) : Snapshot := ⟨header cfg s.size, s.entries⟩

def snoc (s : Book) (d : Side) (o : Order) : Book :=
  match d with
  | .buy => ⟨s.bids ++ [o], s.asks⟩
  | .sell => ⟨s.bids, s.asks ++ [o]⟩

def inSequence (s : Book) (d : Side) (o : Order) : Bool :=
  (d == .sell || s.asks.isEmpty) &&
    (s.side d).all (fun x => before d x.price o.price)

def uncrossed (s : Book) (d : Side) (o : Order) : Bool :=
  (s.side d.flip).all (fun x => !before d o.price x.price)

instance (cfg : Config) (o : Order) : Decidable (o.Valid cfg) := by
  unfold Order.Valid Order.Fits
  infer_instance

def checkEntry (cfg : Config) (s : Book) (e : Entry) : Except SnapshotError Book :=
  match direction e.side with
  | none => .error .invalid_order
  | some d =>
    if ¬ e.order.Valid cfg then .error .invalid_order
    else if inSequence s d e.order = false then .error .invalid_ordering
    else if uncrossed s d e.order = false then .error .crossed_book
    else if e.order.id ∈ s.ids then .error .duplicate_id
    else .ok (snoc s d e.order)

def scan (cfg : Config) (s : Book) : List Entry → Except SnapshotError Book
  | [] => .ok s
  | e :: es =>
    match checkEntry cfg s e with
    | .error err => .error err
    | .ok next => scan cfg next es

/-- Keep the original target on every error, including a late validation failure. -/
def restore (cfg : Config) (s : Book) (snap : Snapshot) : SnapshotError × Book :=
  if s ≠ empty then (.not_empty, s)
  else if snap.meta ≠ header cfg snap.meta.count then (.incompatible, s)
  else if snap.entries.length ≠ snap.meta.count ∨ snap.entries.length > cfg.capacity then
    (.invalid_count, s)
  else
    match scan cfg empty snap.entries with
    | .error err => (err, s)
    | .ok next => (.none, next)

end Mazesoba
