import Mazesoba.Types

/-! A side is a best-first list. Positions inside equal-price runs encode FIFO. -/

namespace Mazesoba

/-- A limit at p is as competitive as or better than q on side d.
This also tests whether a taker at p can trade against a maker at q. -/
def before (d : Side) (p q : Price) : Bool :=
  match d with
  | .buy => decide (q.val ≤ p.val)
  | .sell => decide (p.val ≤ q.val)

@[simp] theorem before_flip (d : Side) (p q : Price) :
    before d.flip p q = before d q p := by cases d <;> rfl

theorem before_trans {d : Side} {x y z : Price}
    (h : before d x y) (k : before d y z) : before d x z := by
  cases d <;> simp [before] at * <;> omega

theorem before_of_not {d : Side} {p q : Price} (h : before d p q = false) :
    before d q p := by
  cases d <;> simp [before] at * <;> omega

structure Book where
  bids : List Order
  asks : List Order
  deriving DecidableEq, Repr

def empty : Book := ⟨[], []⟩

def Book.side (b : Book) : Side → List Order
  | .buy => b.bids
  | .sell => b.asks

def orient (d : Side) (own opp : List Order) : Book :=
  match d with
  | .buy => ⟨own, opp⟩
  | .sell => ⟨opp, own⟩

@[simp] theorem orient_side (b : Book) (d : Side) :
    orient d (b.side d) (b.side d.flip) = b := by cases d <;> rfl

def Book.size (b : Book) : Nat := b.bids.length + b.asks.length
def Book.isEmpty (b : Book) : Bool := b.size == 0
def Book.best (b : Book) (d : Side) : Option Price := ((b.side d).head?).map Order.price
def Book.orders (b : Book) := b.bids ++ b.asks
def Book.ids (b : Book) := b.orders.map Order.id
def Book.entries (b : Book) :=
  b.bids.map (Entry.mk Side.buy.byte) ++ b.asks.map (Entry.mk Side.sell.byte)
def Book.find (b : Book) (id : Nat) : Option Entry :=
  b.entries.find? (fun e => e.order.id == id)

def volume (xs : List Order) := (xs.map (fun o => o.qty.val)).sum
def Book.volume (s : Book) := Mazesoba.volume s.orders
def filled (ts : List Trade) := (ts.map (fun t => t.amount.val)).sum

@[simp] theorem size_orient (d : Side) (xs ys : List Order) :
    (orient d xs ys).size = xs.length + ys.length := by
  cases d <;> simp [orient, Book.size, Nat.add_comm]

def Sorted (d : Side) (xs : List Order) : Prop :=
  xs.Pairwise fun x y => before d x.price y.price = true

structure Good (cfg : Config) (d : Side) (xs ys : List Order) : Prop where
  ownValid : ∀ o ∈ xs, o.Valid cfg
  oppValid : ∀ o ∈ ys, o.Valid cfg
  ownSorted : Sorted d xs
  oppSorted : Sorted d.flip ys
  unique : ((xs ++ ys).map Order.id).Nodup
  capacity : xs.length + ys.length ≤ cfg.capacity
  spread : ∀ x ∈ xs, ∀ y ∈ ys, before d x.price y.price = false

def WF (cfg : Config) (s : Book) : Prop := Good cfg .buy s.bids s.asks

theorem empty_wf (cfg : Config) : WF cfg empty := by
  constructor <;> simp [empty, Sorted]

theorem Good.flip {cfg : Config} {d : Side} {xs ys : List Order}
    (h : Good cfg d xs ys) : Good cfg d.flip ys xs := by
  refine ⟨h.oppValid, h.ownValid, h.oppSorted, ?_, ?_, ?_, ?_⟩
  · simpa using h.ownSorted
  · exact (List.perm_append_comm.map Order.id).nodup h.unique
  · rw [Nat.add_comm]
    exact h.capacity
  · intro y hy x hx
    simpa using h.spread x hx y hy

theorem WF.sides {cfg : Config} {s : Book} (h : WF cfg s) (d : Side) :
    Good cfg d (s.side d) (s.side d.flip) := by
  cases d
  · exact h
  · exact Good.flip h

theorem Good.wf {cfg : Config} {d : Side} {xs ys : List Order} (h : Good cfg d xs ys) :
    WF cfg (orient d xs ys) := by
  cases d
  · exact h
  · exact h.flip

end Mazesoba
