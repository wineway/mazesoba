import Mazesoba.Book

/-! The executable transition. The input order stays immutable during a sweep. -/

namespace Mazesoba

structure Outcome where
  book : Book
  result : Result
  trades : List Trade
  deriving DecidableEq, Repr

def Outcome.events (out : Outcome) : List Event :=
  out.trades.map Event.trade ++ [.result out.result]

def silent (s : Book) (code : Status) : Outcome := ⟨s, ⟨code, ⟨0⟩, ⟨0⟩⟩, []⟩

def eraseId (id : Nat) (xs : List Order) : List Order :=
  xs.filter fun o => o.id != id

def Book.erase (s : Book) (id : Nat) : Book := ⟨eraseId id s.bids, eraseId id s.asks⟩

def cancel (s : Book) (id : Nat) : Outcome :=
  if id ∈ s.ids then silent (s.erase id) .cancelled else silent s .unknown_id

/-- Skip every better or equal price, including the entire same-price queue. -/
def enqueue (d : Side) (o : Order) : List Order → List Order
  | [] => [o]
  | x :: xs =>
    if before d x.price o.price then x :: enqueue d o xs else o :: x :: xs

structure Sweep where
  makers : List Order
  remaining : Nat
  trades : List Trade
  deriving DecidableEq, Repr

def fill (m t : Order) (amount : Nat) : Trade := ⟨m.id, t.id, m.price, ⟨amount⟩⟩

def sweep (d : Side) (t : Order) (r : Nat) : List Order → Sweep
  | [] => ⟨[], r, []⟩
  | m :: ms =>
    if r = 0 ∨ before d t.price m.price = false then ⟨m :: ms, r, []⟩
    else if m.qty.val ≤ r then
      let next := sweep d t (r - m.qty.val) ms
      { next with trades := fill m t m.qty.val :: next.trades }
    else
      ⟨{ m with qty := ⟨m.qty.val - r⟩ } :: ms, 0, [fill m t r]⟩

def proposal (d : Side) (t : Order) (own : List Order) (w : Sweep) : Book :=
  let next := if w.remaining = 0 then own else enqueue d { t with qty := ⟨w.remaining⟩ } own
  orient d next w.makers

def execute (cfg : Config) (s : Book) (d : Side) (t : Order) : Outcome :=
  let w := sweep d t t.qty.val (s.side d.flip)
  let next := proposal d t (s.side d) w
  if cfg.capacity < next.size then silent s .capacity_exceeded
  else ⟨next, ⟨.accepted, ⟨t.qty.val - w.remaining⟩, ⟨w.remaining⟩⟩, w.trades⟩

def step (cfg : Config) (s : Book) : Command → Outcome
  | .cancel id => cancel s id
  | .limit e =>
    match direction e.side with
    | none => silent s .invalid_side
    | some d =>
      if e.order.price.val = 0 then silent s .invalid_price
      else if e.order.qty.val = 0 then silent s .invalid_quantity
      else if e.order.id ∈ s.ids then silent s .duplicate_id
      else execute cfg s d e.order

end Mazesoba
