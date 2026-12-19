import Std

/-! Public values of a single instrument. All units are already scaled. -/

namespace Mazesoba

inductive Width where
  | w64 | w128
  deriving DecidableEq, Repr

def Width.bits : Width → Nat
  | .w64 => 64
  | .w128 => 128

def Width.digits : Width → Nat
  | .w64 => 19
  | .w128 => 38

structure Config where
  pricePrecision : Nat
  qtyPrecision : Nat
  priceWidth : Width
  qtyWidth : Width
  capacity : Nat
  deriving DecidableEq, Repr

def CfgOK (cfg : Config) : Prop :=
  cfg.pricePrecision ≤ cfg.priceWidth.digits ∧ cfg.qtyPrecision ≤ cfg.qtyWidth.digits ∧
  0 < cfg.capacity ∧ cfg.capacity < 2^32

instance (cfg : Config) : Decidable (CfgOK cfg) := by
  unfold CfgOK
  infer_instance

structure Price where
  val : Nat
  deriving DecidableEq, Repr

structure Quantity where
  val : Nat
  deriving DecidableEq, Repr

inductive Side where
  | buy | sell
  deriving DecidableEq, Repr

def Side.flip : Side → Side
  | .buy => .sell
  | .sell => .buy

@[simp] theorem Side.flip_flip (d : Side) : d.flip.flip = d := by cases d <;> rfl

def Side.byte : Side → UInt8
  | .buy => 0
  | .sell => 1

def direction (b : UInt8) : Option Side :=
  if b = 0 then some .buy else if b = 1 then some .sell else none

@[simp] theorem direction_byte (d : Side) : direction d.byte = some d := by
  cases d <;> decide

structure Order where
  id : Nat
  price : Price
  qty : Quantity
  deriving DecidableEq, Repr

/-- Side is implicit inside a queue. Raw input permits malformed direction bytes. -/
structure Entry where
  side : UInt8
  order : Order
  deriving DecidableEq, Repr

inductive Command where
  | limit (e : Entry)
  | cancel (id : Nat)
  deriving DecidableEq, Repr

def Order.Fits (cfg : Config) (o : Order) : Prop :=
  o.id < 2^64 ∧ o.price.val < 2^cfg.priceWidth.bits ∧ o.qty.val < 2^cfg.qtyWidth.bits

def Fits (cfg : Config) : Command → Prop
  | .limit e => e.order.Fits cfg
  | .cancel id => id < 2^64

def Order.Valid (cfg : Config) (o : Order) : Prop :=
  o.Fits cfg ∧ 0 < o.price.val ∧ 0 < o.qty.val

inductive Status where
  | accepted | cancelled | invalid_side | invalid_price | invalid_quantity
  | duplicate_id | unknown_id | capacity_exceeded
  deriving DecidableEq, Repr

structure Result where
  code : Status
  filled : Quantity
  remaining : Quantity
  deriving DecidableEq, Repr

structure Trade where
  maker : Nat
  taker : Nat
  price : Price
  amount : Quantity
  deriving DecidableEq, Repr

inductive Event where
  | trade (t : Trade)
  | result (r : Result)
  deriving DecidableEq, Repr

end Mazesoba
