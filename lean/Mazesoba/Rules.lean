import Mazesoba.Step

/-! Independent rules. The allocation at a maker uses the sum of all original
eligible quantities ahead of it, even if the taker has already run out. -/

namespace Mazesoba

def allocation (d : Side) (t : Order) (prior : Nat) : List Order → Sweep
  | [] => ⟨[], t.qty.val - prior, []⟩
  | m :: ms =>
    if before d t.price m.price then
      let amount := min m.qty.val (t.qty.val - prior)
      let tail := allocation d t (prior + m.qty.val) ms
      let makers := if amount = 0 then m :: tail.makers
        else if amount = m.qty.val then tail.makers
        else { m with qty := ⟨m.qty.val - amount⟩ } :: tail.makers
      let trades := if amount = 0 then tail.trades
        else ⟨m.id, t.id, m.price, ⟨amount⟩⟩ :: tail.trades
      ⟨makers, tail.remaining, trades⟩
    else ⟨m :: ms, t.qty.val - prior, []⟩

def eligible (s : Book) (d : Side) (t : Order) : Prop :=
  ∃ m ∈ s.side d.flip, before d t.price m.price = true

instance (s : Book) (d : Side) (t : Order) : Decidable (eligible s d t) := by
  unfold eligible
  infer_instance

/-- Capacity depends only on the input state and the possibility of a trade. -/
def atCapacity (cfg : Config) (s : Book) (d : Side) (t : Order) : Prop :=
  s.size = cfg.capacity ∧ ¬ eligible s d t

instance (cfg : Config) (s : Book) (d : Side) (t : Order) :
    Decidable (atCapacity cfg s d t) := by
  unfold atCapacity
  infer_instance

def acceptedOutput (s : Book) (d : Side) (t : Order) : Outcome :=
  let a := allocation d t 0 (s.side d.flip)
  let own := s.side d
  let prior := fun x : Order => before d x.price t.price
  let residual := { t with qty := ⟨a.remaining⟩ }
  let next := if a.remaining = 0 then own
    else own.takeWhile prior ++ residual :: own.dropWhile prior
  ⟨orient d next a.makers, ⟨.accepted, ⟨filled a.trades⟩, ⟨a.remaining⟩⟩, a.trades⟩

/-- Exactly the specified observation for each disjoint case.
The definition uses neither the executable step nor the recursive sweep. -/
def Legal (cfg : Config) (s : Book) (c : Command) (out : Outcome) : Prop :=
  match c with
  | .cancel id =>
    if id ∈ s.ids then
      let keep := fun o : Order => o.id != id
      out = ⟨⟨s.bids.filter keep, s.asks.filter keep⟩, ⟨.cancelled, ⟨0⟩, ⟨0⟩⟩, []⟩
    else out = ⟨s, ⟨.unknown_id, ⟨0⟩, ⟨0⟩⟩, []⟩
  | .limit e =>
    match direction e.side with
    | none => out = ⟨s, ⟨.invalid_side, ⟨0⟩, ⟨0⟩⟩, []⟩
    | some d =>
      if e.order.price.val = 0 then out = ⟨s, ⟨.invalid_price, ⟨0⟩, ⟨0⟩⟩, []⟩
      else if e.order.qty.val = 0 then out = ⟨s, ⟨.invalid_quantity, ⟨0⟩, ⟨0⟩⟩, []⟩
      else if e.order.id ∈ s.ids then out = ⟨s, ⟨.duplicate_id, ⟨0⟩, ⟨0⟩⟩, []⟩
      else if atCapacity cfg s d e.order then
        out = ⟨s, ⟨.capacity_exceeded, ⟨0⟩, ⟨0⟩⟩, []⟩
      else out = acceptedOutput s d e.order

end Mazesoba
