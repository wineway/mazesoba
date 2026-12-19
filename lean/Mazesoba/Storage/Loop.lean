import Mazesoba.Storage.Maker

/-! The trade sink runs before mutation. Even a fault retains every
already emitted trade. Fuel counts removable orders, never price ticks. -/

namespace Mazesoba.Storage

structure Stream (α : Type) where
  trades : List Trade
  answer : Option α
  deriving Repr

variable {α σ : Type}

def done (x : α) : Stream α := ⟨[], some x⟩
def fault : Stream α := ⟨[], none⟩
def emit (t : Trade) (next : Stream α) : Stream α := ⟨t :: next.trades, next.answer⟩

structure Ops (σ : Type) where
  peek : σ → Side → Option (Option Item)
  remove : σ → Side → Item → Option σ
  reduce : σ → Side → Item → Nat → Option σ

/-- The contract is conditional only in the generic loop theorem. Keeps
describes the addresses retained across erasures, in execution order. -/
structure Contract (ops : Ops σ) (rel : σ → Book → Prop) (keeps : σ → σ → Prop) : Prop where
  refl : ∀ a, keeps a a
  trans : ∀ {a b c}, keeps a b → keeps b c → keeps a c
  empty : ∀ {b s d}, rel b s → s.side d = [] → ops.peek b d = some none
  head : ∀ {b s d m ms}, rel b s → s.side d = m :: ms →
    ∃ x, ops.peek b d = some (some x) ∧ x.order = m ∧
      (∃ out, ops.remove b d x = some out ∧ rel out (orient d ms (s.side d.flip)) ∧ keeps b out) ∧
      (∀ q, 0 < q → q < m.qty.val → ∃ out, ops.reduce b d x q = some out ∧
        rel out (orient d ({m with qty := ⟨q⟩} :: ms) (s.side d.flip)) ∧ keeps b out)

def loop (ops : Ops σ) (d : Side) (t : Order) (b : σ) (r fuel : Nat) : Stream (σ × Nat) :=
  if r = 0 then done (b, 0) else
  match ops.peek b d.flip with
  | none => fault
  | some none => done (b, r)
  | some (some x) =>
    if before d t.price x.order.price = false then done (b, r) else
    match fuel with
    | 0 => fault
    | k + 1 =>
      if x.order.qty.val ≤ r then
        emit (fill x.order t x.order.qty.val)
          (match ops.remove b d.flip x with
          | none => fault
          | some out => loop ops d t out (r - x.order.qty.val) k)
      else
        emit (fill x.order t r)
          (match ops.reduce b d.flip x (x.order.qty.val - r) with
          | none => fault
          | some out => done (out, 0))

theorem orient_flip (d : Side) (xs ys : List Order) :
    orient d.flip xs ys = orient d ys xs := by cases d <;> rfl

/-- All completed iterations remove exactly one maker except for the
terminal partial fill. The sink prefix survives each recursive call. -/
theorem loop_ok {ops : Ops σ} {rel : σ → Book → Prop} {keeps : σ → σ → Prop}
    (ok : Contract ops rel keeps) (d : Side) (t : Order)
    {b : σ} {s : Book} (rep : rel b s) (r fuel : Nat) (ms : List Order)
    (eq : s.side d.flip = ms) (enough : ms.length ≤ fuel) :
    let w := sweep d t r ms
    ∃ out, loop ops d t b r fuel = ⟨w.trades, some (out, w.remaining)⟩ ∧
      rel out (orient d (s.side d) w.makers) ∧ keeps b out ∧ (w.trades = [] → out = b) := by
  have unchanged : rel b (orient d (s.side d) ms) := by rw [← eq, orient_side]; exact rep
  induction ms generalizing s b r fuel with
  | nil =>
    refine ⟨b, ?_, unchanged, ok.refl _, fun _ => rfl⟩
    rw [loop]
    by_cases h : r = 0 <;> simp [sweep, h, ok.empty rep eq, done]
  | cons m ms ih =>
    obtain ⟨x, peek, order, rem, red⟩ := ok.head rep eq
    dsimp only
    rw [loop, sweep]
    by_cases stop : r = 0 ∨ before d t.price m.price = false
    · rw [if_pos stop]
      refine ⟨b, ?_, unchanged, ok.refl _, fun _ => rfl⟩
      by_cases h : r = 0
      · simp [h, done]
      · simp [h, peek, order, stop.resolve_left h, done]
    rw [if_neg stop, if_neg (fun hz => stop (.inl hz)), peek]
    cases fuel with
    | zero => simp at enough
    | succ n =>
      have crosses : before d t.price m.price ≠ false := fun miss => stop (.inr miss)
      simp only [order, if_neg crosses]
      by_cases full : m.qty.val ≤ r
      · obtain ⟨next, removed, rnext, stable⟩ := rem
        rw [Side.flip_flip, orient_flip] at rnext
        have bound : ms.length ≤ n := Nat.le_of_succ_le_succ enough
        obtain ⟨out, result, post, still, _⟩ :=
          ih rnext (r - m.qty.val) n (opp_side ..) bound (by rw [own_side]; exact rnext)
        rw [own_side] at post
        rw [if_pos full, if_pos full]
        exact ⟨out, by simp only [removed, result, emit], post, ok.trans stable still, by simp⟩
      · have nz : r ≠ 0 := fun h => stop (.inl h)
        obtain ⟨out, reduced, post, stable⟩ := red (m.qty.val - r) (by omega) (by omega)
        rw [Side.flip_flip, orient_flip] at post
        rw [if_neg full, if_neg full]
        exact ⟨out, by simp [reduced, emit, done], post, stable, by simp⟩

def concrete (cfg : Config) (p : Policy) : Ops (Impl p cfg.priceWidth) :=
  ⟨Impl.peek, removeMaker cfg, reduceHead⟩

def retained {p : Policy} {w : Width} (b out : Impl p w) :=
  p.ids ≠ .linear → out.ids ⊆ b.ids

theorem concrete_ok (cfg : Config) (p : Policy) :
    Contract (concrete cfg p) (Rep cfg) retained := by
  refine ⟨fun _ _ => List.Subset.refl _, fun h k g => List.Subset.trans (k g) (h g),
    fun r nil => peek_empty r nil, ?_⟩
  intro b s d m ms r head
  obtain ⟨x, peek, live, order⟩ := peek_head r head
  refine ⟨x, peek, order, maker_removed r head live order, ?_⟩
  intro q pos lt
  obtain ⟨out, changed, valid, same⟩ := head_reduced r head live order pos lt
  exact ⟨out, changed, valid, fun _ => by rw [same]; exact List.Subset.refl _⟩

end Mazesoba.Storage
