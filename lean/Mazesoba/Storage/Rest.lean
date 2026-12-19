import Mazesoba.Storage.Allocation

namespace Mazesoba.Storage

namespace Item

def link (d : Side) (x : Item) : List Item → List Item
  | [] => [x]
  | a :: as' =>
    if before d a.order.price x.order.price then a :: link d x as'
    else x :: a :: as'

theorem link_perm (d : Side) (x : Item) (ys : List Item) : (x :: ys).Perm (link d x ys) := by
  induction ys with
  | nil => exact .refl _
  | cons a as' ih =>
    rw [link]
    split
    · exact (List.Perm.swap ..).trans (ih.cons a)
    · exact .refl _

theorem link_orders (d : Side) (x : Item) (ys : List Item) :
    (link d x ys).map order = enqueue d x.order (ys.map order) := by
  induction ys with
  | nil => rfl
  | cons a as' ih =>
    rw [link, List.map_cons, enqueue]
    split <;> simp [ih]

/-- In the affected queue, the splice writes exactly the old tail's
next pointer and the new node's prev pointer. Other queues do not change. -/
theorem link_fifo (d : Side) (x : Item) {ys : List Item}
    (ord : Sorted d (ys.map order)) (q : Nat) :
    (link d x ys).filter (fun a => a.key == q) =
      ys.filter (fun a => a.key == q) ++ (if q = x.key then [x] else []) := by
  induction ys with
  | nil =>
    by_cases e : q = x.key
    · simp [link, e]
    · simp [link, e, Ne.symm e]
  | cons y ys ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp (List.pairwise_map.mp ord)
    rw [link]
    split
    next better =>
      rw [List.filter_cons, ih (List.pairwise_map.mpr tail), List.filter_cons]
      split <;> rfl
    next worse =>
      have none : ∀ a ∈ y::ys, a.key ≠ x.key := by
        intro a ha eq
        have price : a.order.price = x.order.price := congrArg Price.mk eq
        apply worse
        rw [← price]
        rcases List.mem_cons.mp ha with rfl | mem
        · cases d <;> simp [before]
        exact first a mem
      by_cases same : q = x.key
      · subst q
        have empty := List.filter_eq_nil_iff.mpr
          (show ∀ a ∈ y :: ys, ¬ (a.key == x.key) = true from fun a ha => by simp [none _ ha])
        rw [List.filter_cons, empty]
        simp
      · rw [List.filter_cons_of_neg (by simp [Ne.symm same]), if_neg same, List.append_nil]

end Item

variable {p : Policy} {cfg : Config} {b : Impl p cfg.priceWidth}
  {s : Book} {d : Side} {o : Order} {addr : Id.Addr}

def rest (cfg : Config) (b : Impl p cfg.priceWidth) (d : Side) (o : Order) (addr : Id.Addr) :
    Option (Impl p cfg.priceWidth) :=
  match getLevel cfg b d o.price.val with
  | none => none
  | some level =>
    match b.orders.acquire cfg.capacity with
    | none => none
    | some (slot, orders) =>
      if addr ∈ b.ids.map Id.Cell.addr then none else
      let lane : Lane p cfg.priceWidth :=
        ⟨Item.link d ⟨slot, o⟩ (b.lane d).items, level.index, level.top⟩
      (Id.Fields.reserve p.ids cfg.capacity b.fields ⟨addr, o.id, slot⟩).bind fun fields =>
        Impl.checked cfg (Impl.combine d lane (b.lane d.flip) orders level.pool
          (Id.insert b.ids addr o.id slot) fields)

theorem rest_ok (r : Rep cfg b s) (clear : ∀ y ∈ s.side d.flip, before d o.price y.price = false)
    (valid : o.Valid cfg) (fresh : o.id ∉ s.ids) (room : s.size < cfg.capacity)
    (v : Id.Vacancy p.ids cfg.capacity b.ids o.id addr) :
    let own := enqueue d o (s.side d)
    ∃ out, rest cfg b d o addr = some out ∧ Rep cfg out (orient d own (s.side d.flip)) := by
  have old := r.lane d
  have ids : o.id ∉ (s.side d ++ s.side d.flip).map Order.id :=
    fun mem => fresh ((ids_sides ..).mp mem)
  have cap := size_sides s d
  have good := good_enqueue (r.wf.sides d) valid ids (by omega) clear
  obtain ⟨level, create, ok, _⟩ := get_level_allocates r room valid.1.2.1 d
  obtain ⟨slot, orders, alloc, pool, free, _⟩ := Pool.acquire_ok (r.orders d)
    (by rw [List.length_map, r.item_count]; exact room)
  let item : Item := ⟨slot, o⟩
  let lane : Lane p cfg.priceWidth := ⟨Item.link d item (b.lane d).items, level.index, level.top⟩
  have unused : slot ∉ b.ids.map Id.Cell.slot := fun mem => free ((r.slots d).mem_iff.mp mem)
  have space : b.ids.length < cfg.capacity := by rw [r.id_size]; exact room
  obtain ⟨fields, write, maintained⟩ := Id.Fields.reserve_ok (x := ⟨addr, o.id, slot⟩)
    r.fields r.cfgOK.2.2.2 space v.inside unused
  let new := Impl.combine d lane (b.lane d.flip) orders level.pool
    (Id.insert b.ids addr o.id slot) fields
  have view : View d lane (enqueue d o (s.side d)) := by
    refine ⟨?_, ok.valid, ?_, ok.cache⟩
    · dsimp only [lane]
      rw [Item.link_orders, old.decoded]
    · intro k
      dsimp only [lane]
      rw [ok.covered, old.covered, prices, prices]
      have perm := (enqueue_perm d o (s.side d)).map (fun a => a.price.val)
      rw [← perm.mem_iff, List.map_cons, List.mem_cons]
  have perm := (Item.link_perm d item (b.lane d).items).append_right (b.lane d.flip).items
  have indexed := r.ids.insert v (fun mem => fresh (r.keys.mem_iff.mp mem)) unused space
  have rep : Rep cfg new (orient d (enqueue d o (s.side d)) (s.side d.flip)) := by
    exact assemble r.policy good.wf (by rw [own_side]; exact view) (by rw [opp_side]; exact r.lane _)
      (pool.perm (perm.map Item.slot)) ok.pool indexed maintained
      (((r.table d).cons item.binding).trans (perm.map Item.binding))
  refine ⟨new, ?_, rep⟩
  simp only [rest, create, alloc, if_neg v.free, write, Option.some_bind]
  exact rep.checked

end Mazesoba.Storage
