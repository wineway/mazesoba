import Mazesoba.Storage.Remove

namespace Mazesoba.Storage

variable {p : Policy} {w : Width} {cfg : Config} {b : Impl p cfg.priceWidth}
  {s : Book} {x : Item} {d : Side} {m : Order} {ms : List Order} {q : Nat}

/-- Follow the cached level to the head of its FIFO. The two levels of
option distinguish a broken link from an empty side. -/
def Impl.peek (b : Impl p w) (d : Side) : Option (Option Item) :=
  let a := b.lane d
  match a.cache with
  | none => some none
  | some row =>
    if b.levels.live row.slot then
      match (a.links.get row.slot).next.start with
      | none => none
      | some slot =>
        if b.orders.live slot then (fetchItem a.items slot).map some else none
    else none

theorem peek_empty (r : Rep cfg b s) (empty : s.side d = []) : b.peek d = some none := by
  have top := (r.lane d).top (r.wf.sides d).ownSorted
  rw [empty] at top
  have no : (b.lane d).cache = none := by simpa using top
  simp [Impl.peek, no]

theorem peek_head (r : Rep cfg b s) (head : s.side d = m :: ms) :
    ∃ x, b.peek d = some (some x) ∧ (b.lane d).items.head? = some x ∧ x.order = m := by
  have v := r.lane d
  have top := v.top (r.wf.sides d).ownSorted
  rw [head, List.head?_cons] at top
  change _ = some m.price at top
  obtain ⟨row, cache, price⟩ := Option.map_eq_some.mp top
  have live := Rows.top_mem (v.cache.symm.trans cache)
  have value : row.key = m.price.val := congrArg Price.val price
  have orders := v.decoded
  rw [head] at orders
  cases eq : (b.lane d).items with
  | nil => simp [eq] at orders
  | cons x xs =>
    rw [eq, List.map_cons, List.cons.injEq] at orders
    have mem : x ∈ (b.lane d).items := by rw [eq]; simp
    refine ⟨x, ?_, rfl, orders.1⟩
    have same : x.key = row.key := by rw [value, Item.key, orders.1]
    have first := (v.linked _ live).head
    simp [Lane.queue, eq, same] at first
    have found : fetchItem (b.lane d).items x.slot = some x := find_key (r.lane_slots d) mem
    simp only [Impl.peek, cache, (r.level_safe live).1, if_true, first,
      (r.no_dangling mem).1, found]
    rfl

def removeMaker (cfg : Config) (b : Impl p cfg.priceWidth) (d : Side) (x : Item) :=
  let hint := b.fields.saved x.slot
  (Id.makerUsing b.fields.count p cfg.capacity b.ids x.order.id x.slot hint).bind
    (fun cell => remove cfg b d x cell)

theorem maker_removed (r : Rep cfg b s) (head : s.side d = m :: ms)
    (live : (b.lane d).items.head? = some x) (order : x.order = m) :
    ∃ out, removeMaker cfg b d x = some out ∧ Rep cfg out (orient d ms (s.side d.flip)) ∧
      (p.ids ≠ .linear → out.ids ⊆ b.ids) := by
  have mem := List.mem_of_mem_head? live
  obtain ⟨c, exists', link⟩ := r.linked mem
  have hit := Id.Fields.maker_ok r.fields r.ids r.cfgOK.2.2.1 r.cfgOK.2.2.2 exists'
  have key : c.key = x.order.id := congrArg Binding.id link
  have slot : c.slot = x.slot := congrArg Binding.slot link
  rw [key, slot] at hit
  obtain ⟨out, done, valid, stable⟩ := remove_ok r mem exists' link
  rw [order, erase_head r.wf head] at valid
  exact ⟨out, by simp [removeMaker, hit, done], valid, stable⟩

/-- A partial fill writes only the head quantity. No link, slot, hint or
cached level changes. -/
def reduceHead (b : Impl p w) (d : Side) (x : Item) (q : Nat) : Option (Impl p w) :=
  let a := b.lane d
  if a.items.head? ≠ some x then none else
  let y : Item := { x with order := {x.order with qty := ⟨q⟩} }
  let front := {a with items := y :: a.items.tail}
  some (Impl.combine d front (b.lane d.flip) b.orders b.levels b.ids b.fields b.arena)

theorem head_reduced (r : Rep cfg b s) (head : s.side d = m :: ms)
    (live : (b.lane d).items.head? = some x) (order : x.order = m)
    (pos : 0 < q) (lt : q < m.qty.val) :
    let changed := {m with qty := ⟨q⟩} :: ms
    ∃ out, reduceHead b d x q = some out ∧ Rep cfg out (orient d changed (s.side d.flip)) ∧
      out.ids = b.ids := by
  obtain ⟨xs, items⟩ := List.head?_eq_some_iff.mp live
  have v := r.lane d
  have decoded := v.decoded
  rw [items, head, List.map_cons, List.cons.injEq] at decoded
  let y : Item := { x with order := {x.order with qty := ⟨q⟩} }
  let a := {b.lane d with items := y :: xs}
  let out := Impl.combine d a (b.lane d.flip) b.orders b.levels b.ids b.fields b.arena
  have wf : WF cfg (orient d ({m with qty := ⟨q⟩} :: ms) (s.side d.flip)) := by
    have old := (r.wf.sides d).flip
    rw [head] at old
    have updated := (old.remainder (.reduce m ms q pos lt)).flip
    rw [Side.flip_flip] at updated
    exact updated.wf
  have slots := r.orders d
  have indexed := r.table d
  rw [Impl.items, items] at slots indexed
  refine ⟨out, ?_, ?_, ?_⟩
  · simp [reduceHead, live, items, out, a, y, Impl.combine]
  · refine assemble r.policy wf ?_ (by rw [opp_side]; exact r.lane d.flip)
      slots (r.levels d) r.ids (by rw [← node_count b d]; exact r.arena) r.fields indexed
    rw [own_side]
    refine ⟨?_, v.index, ?_, v.cache, ?_⟩
    · simp [a, y, order, decoded.2]
    · intro k
      have he := v.covered k
      rw [head] at he
      exact he
    · intro row mem
      have prior := v.linked row mem
      have eq : (a.queue row.key).map Item.slot =
          ((b.lane d).queue row.key).map Item.slot := by
        simp only [a, y, Lane.queue, items, List.filter_cons, Item.key]
        split <;> rfl
      rw [eq]
      exact prior
  · unfold out
    cases d <;> rfl

end Mazesoba.Storage
