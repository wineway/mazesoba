import Mazesoba.Replay

/-! A second, executable transition with genuinely bounded order, trade and
result fields. Cardinalities remain mathematical list lengths. The proposal
may contain N+1 entries even when N is the maximum 32-bit capacity. -/

namespace Mazesoba.Words

abbrev P (cfg : Config) := BitVec cfg.priceWidth.bits
abbrev Q (cfg : Config) := BitVec cfg.qtyWidth.bits
abbrev ID := BitVec 64

structure WOrder (cfg : Config) where
  id : ID
  price : P cfg
  qty : Q cfg

structure WBook (cfg : Config) where
  bids : List (WOrder cfg)
  asks : List (WOrder cfg)

inductive WCommand (cfg : Config) where
  | limit (side : UInt8) (o : WOrder cfg)
  | cancel (id : ID)

structure WTrade (cfg : Config) where
  maker : ID
  taker : ID
  price : P cfg
  amount : Q cfg

structure WSweep (cfg : Config) where
  makers : List (WOrder cfg)
  remaining : Q cfg
  trades : List (WTrade cfg)

structure WOutcome (cfg : Config) where
  book : WBook cfg
  code : Status
  filled : Q cfg
  remaining : Q cfg
  trades : List (WTrade cfg)

variable {cfg : Config}

def encodeOrder (cfg : Config) (o : Order) : WOrder cfg :=
  ⟨BitVec.ofNat 64 o.id, BitVec.ofNat _ o.price.val, BitVec.ofNat _ o.qty.val⟩

def encodeBook (cfg : Config) (s : Book) : WBook cfg :=
  ⟨s.bids.map (encodeOrder cfg), s.asks.map (encodeOrder cfg)⟩

def encodeCommand (cfg : Config) : Command → WCommand cfg
  | .cancel id => .cancel (BitVec.ofNat 64 id)
  | .limit e => .limit e.side (encodeOrder cfg e.order)

def WOrder.decode (o : WOrder cfg) : Order := ⟨o.id.toNat, ⟨o.price.toNat⟩, ⟨o.qty.toNat⟩⟩
def WBook.decode (s : WBook cfg) : Book := ⟨s.bids.map WOrder.decode, s.asks.map WOrder.decode⟩
def WCommand.decode : WCommand cfg → Command
  | .cancel id => .cancel id.toNat
  | .limit side o => .limit ⟨side, o.decode⟩

def WTrade.decode (f : WTrade cfg) : Trade :=
  ⟨f.maker.toNat, f.taker.toNat, ⟨f.price.toNat⟩, ⟨f.amount.toNat⟩⟩

def WSweep.decode (w : WSweep cfg) : Sweep :=
  ⟨w.makers.map WOrder.decode, w.remaining.toNat, w.trades.map WTrade.decode⟩

def WOutcome.decode (out : WOutcome cfg) : Outcome :=
  ⟨out.book.decode, ⟨out.code, ⟨out.filled.toNat⟩, ⟨out.remaining.toNat⟩⟩,
    out.trades.map WTrade.decode⟩

def WBook.side (s : WBook cfg) : Side → List (WOrder cfg)
  | .buy => s.bids
  | .sell => s.asks

def WBook.ids (s : WBook cfg) := (s.bids ++ s.asks).map WOrder.id

def wBefore (d : Side) (x y : P cfg) : Bool :=
  match d with
  | .buy => decide (y ≤ x)
  | .sell => decide (x ≤ y)

def wEnqueue (d : Side) (o : WOrder cfg) : List (WOrder cfg) → List (WOrder cfg)
  | [] => [o]
  | x :: xs => if wBefore d x.price o.price then x :: wEnqueue d o xs else o :: x :: xs

def wSweep (d : Side) (t : WOrder cfg) (r : Q cfg) : List (WOrder cfg) → WSweep cfg
  | [] => ⟨[], r, []⟩
  | m :: ms =>
    if r = 0 ∨ wBefore d t.price m.price = false then ⟨m :: ms, r, []⟩
    else if m.qty ≤ r then
      let next := wSweep d t (r - m.qty) ms
      { next with trades := ⟨m.id, t.id, m.price, m.qty⟩ :: next.trades }
    else
      ⟨{ m with qty := m.qty - r } :: ms, 0, [⟨m.id, t.id, m.price, r⟩]⟩

def wProposal (d : Side) (t : WOrder cfg) (own : List (WOrder cfg)) (w : WSweep cfg) :
    WBook cfg :=
  let next := if w.remaining = 0 then own else wEnqueue d { t with qty := w.remaining } own
  match d with
  | .buy => ⟨next, w.makers⟩
  | .sell => ⟨w.makers, next⟩

def wSilent (s : WBook cfg) (code : Status) : WOutcome cfg := ⟨s, code, 0, 0, []⟩

def wExecute (s : WBook cfg) (d : Side) (t : WOrder cfg) : WOutcome cfg :=
  let w := wSweep d t t.qty (s.side d.flip)
  let next := wProposal d t (s.side d) w
  if cfg.capacity < next.bids.length + next.asks.length then wSilent s .capacity_exceeded
  else ⟨next, .accepted, t.qty - w.remaining, w.remaining, w.trades⟩

def wStep (s : WBook cfg) : WCommand cfg → WOutcome cfg
  | .cancel id =>
    if id ∈ s.ids then
      let keep := fun o : WOrder cfg => o.id != id
      wSilent ⟨s.bids.filter keep, s.asks.filter keep⟩ .cancelled
    else wSilent s .unknown_id
  | .limit b t =>
    match direction b with
    | none => wSilent s .invalid_side
    | some d =>
      if t.price = 0 then wSilent s .invalid_price
      else if t.qty = 0 then wSilent s .invalid_quantity
      else if t.id ∈ s.ids then wSilent s .duplicate_id
      else wExecute s d t

/-- Only the callbacks and final book are decoded. Every intermediate state
passed to the next command is a bounded book. -/
def wRun (s : WBook cfg) : List (WCommand cfg) → Execution
  | [] => (s.decode, [])
  | c :: cs =>
    let out := wStep s c
    let tail := wRun out.book cs
    (tail.1, out.decode.events ++ tail.2)

end Mazesoba.Words
