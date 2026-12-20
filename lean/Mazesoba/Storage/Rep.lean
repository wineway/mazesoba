import Mazesoba.Storage.IdState
import Mazesoba.Storage.Fifo
import Mazesoba.Storage.NodePool
import Mazesoba.Storage.OrderPool
import Mazesoba.Storage.PriceEdit
import Mazesoba.Proofs.Milestone

/-! Representation of a single owner between commands and between maker
removals. A side stores the live queue walks in price order. Slots and
tree shapes survive across commands. No equality of physical layouts is
required on restart. -/

namespace Mazesoba.Storage

structure Item where
  slot : Nat
  order : Order
  deriving DecidableEq, Repr

def Item.binding (x : Item) : Binding := ⟨x.order.id, x.slot⟩
def Item.key (x : Item) := x.order.price.val
def prices (os : List Order) := os.map fun o => o.price.val

structure Lane (p : Policy) (w : Width) where
  items : List Item
  index : Index p w
  cache : Option Row
  links : Fifo.Table
  deriving Repr

def Lane.queue {p : Policy} {w : Width} (a : Lane p w) (key : Nat) :=
  a.items.filter (fun x => x.key == key)

structure View {p : Policy} {w : Width} (d : Side) (a : Lane p w) (xs : List Order) : Prop where
  decoded : a.items.map Item.order = xs
  index : a.index.OK
  covered : ∀ key, key ∈ Rows.keys a.index.rows ↔ key ∈ prices xs
  cache : a.cache = Rows.top d a.index.rows
  linked : ∀ row ∈ a.index.rows, Fifo.OK (a.links.get row.slot) ((a.queue row.key).map Item.slot)

structure Impl (p : Policy) (w : Width) where
  bid : Lane p w
  ask : Lane p w
  orders : OrderPool
  levels : Pool
  ids : Id.Table
  fields : Id.Fields
  arena : Arena.State
  deriving Repr

variable {p : Policy} {w : Width} {cfg : Config} {s : Book} {d : Side} {xs : List Order}
  {a : Lane p w} {b : Impl p cfg.priceWidth}

namespace Impl

def lane (b : Impl p w) : Side → Lane p w
  | .buy => b.bid
  | .sell => b.ask

def combine (d : Side) (a other : Lane p w) (orders : OrderPool) (levels : Pool) (ids : Id.Table)
    (fields : Id.Fields) (arena : Arena.State) : Impl p w :=
  match d with
  | .buy => ⟨a, other, orders, levels, ids, fields, arena⟩
  | .sell => ⟨other, a, orders, levels, ids, fields, arena⟩

def items (b : Impl p w) (d : Side) := (b.lane d).items ++ (b.lane d.flip).items
def rows (b : Impl p w) (d : Side) := (b.lane d).index.rows ++ (b.lane d.flip).index.rows
def trees (b : Impl p w) := b.bid.index.trees ++ b.ask.index.trees

def checked (cfg : Config) (b : Impl p cfg.priceWidth) :=
  if Arena.used b.trees + 2 ≤ p.capacity cfg.priceWidth cfg.capacity then some b else none

def init (p : Policy) (cfg : Config) : Impl p cfg.priceWidth :=
  let side : Lane p cfg.priceWidth := ⟨[], .blank p cfg.priceWidth, none, {}⟩
  ⟨side, side, .init p.storage cfg.capacity, .clear, [], .clear, {}⟩

@[simp] theorem lane_combine (d : Side) (a c : Lane p w) (os : OrderPool) (ls : Pool) (ids : Id.Table)
    (fields : Id.Fields) (arena : Arena.State) : (combine d a c os ls ids fields arena).lane d = a := by cases d <;> rfl

@[simp] theorem other_combine (d : Side) (a c : Lane p w) (os : OrderPool) (ls : Pool) (ids : Id.Table)
    (fields : Id.Fields) (arena : Arena.State) : (combine d a c os ls ids fields arena).lane d.flip = c := by cases d <;> rfl

end Impl

def Impl.nodeCount (b : Impl p w) := Arena.used b.trees

theorem node_count (b : Impl p cfg.priceWidth) (d : Side) :
    b.nodeCount = (b.lane d).index.nodes + (b.lane d.flip).index.nodes := by
  rw [Impl.nodeCount, Impl.trees, Index.paired]
  cases d
  · rfl
  · exact Nat.add_comm ..

/-- The order table is a bijection by the two pool and ID uniqueness
conditions. Each level has a queue, and no queue lacks a level. -/
structure Rep (cfg : Config) {p : Policy} (b : Impl p cfg.priceWidth) (s : Book) : Prop where
  policy : p.OK cfg
  wf : WF cfg s
  lane : ∀ d, View d (b.lane d) (s.side d)
  orders : ∀ d, OrderPool.OK p.storage cfg.capacity b.orders ((b.items d).map Item.slot)
  levels : ∀ d, Pool.OK cfg.capacity b.levels ((b.rows d).map Row.slot)
  ids : Id.OK p.ids cfg.capacity b.ids
  arena : Arena.State.OK (p.capacity cfg.priceWidth cfg.capacity) b.arena b.nodeCount
  fields : Id.Fields.Coherent p.ids cfg.capacity b.ids b.fields
  table : ∀ d, (b.ids.map Id.Cell.data).Perm ((b.items d).map Item.binding)

@[simp] theorem own_side (d : Side) (xs ys : List Order) :
    (orient d xs ys).side d = xs := by cases d <;> rfl

@[simp] theorem opp_side (d : Side) (xs ys : List Order) :
    (orient d xs ys).side d.flip = ys := by cases d <;> rfl

theorem assemble {a c : Lane p cfg.priceWidth} {os : OrderPool} {ls : Pool} {ids : Id.Table}
    {fields : Id.Fields} {arena : Arena.State}
    (policy : p.OK cfg) (wf : WF cfg s)
    (front : View d a (s.side d)) (back : View d.flip c (s.side d.flip))
    (orders : OrderPool.OK p.storage cfg.capacity os ((a.items ++ c.items).map Item.slot))
    (levels : Pool.OK cfg.capacity ls ((a.index.rows ++ c.index.rows).map Row.slot))
    (index : Id.OK p.ids cfg.capacity ids)
    (funded : Arena.State.OK (p.capacity cfg.priceWidth cfg.capacity) arena
      (a.index.nodes + c.index.nodes))
    (maintained : Id.Fields.Coherent p.ids cfg.capacity ids fields)
    (table : (ids.map Id.Cell.data).Perm ((a.items ++ c.items).map Item.binding)) :
    Rep cfg (Impl.combine d a c os ls ids fields arena) s := by
  have ro := orders.perm (List.perm_append_comm.map Item.slot)
  have rl := levels.perm (List.perm_append_comm.map Row.slot)
  have rt := table.trans (List.perm_append_comm.map Item.binding)
  have funded' : Arena.State.OK (p.capacity cfg.priceWidth cfg.capacity)
      (Impl.combine d a c os ls ids fields arena).arena
      (Impl.combine d a c os ls ids fields arena).nodeCount := by
    rw [node_count _ d, Impl.lane_combine, Impl.other_combine]
    cases d <;> exact funded
  cases d <;> constructor
  all_goals first | assumption | (intro e; cases e <;> assumption)

theorem init_rep (policy : p.OK cfg) : Rep cfg (Impl.init p cfg) empty := by
  constructor
  · exact policy
  · exact empty_wf cfg
  · intro d
    cases d <;> exact ⟨rfl, Index.blank_ok .., by intro; rfl, rfl, by intro row mem; contradiction⟩
  · intro d
    cases d <;> exact OrderPool.init_ok _ _
  · intro d
    cases d <;> exact Pool.clear_ok _
  · exact Id.OK.empty ..
  · have empty : (Impl.init p cfg).nodeCount = 0 := by
      cases h : p.hybrid <;>
        simp [Impl.nodeCount, Impl.trees, Impl.init, Index.blank, Index.trees, h, Arena.used,
          Sparse.blank, Tree.Root.blank, Tree.Root.nodes, Tree.Root.size, Tree.span_leaf]
    rw [empty]
    exact Arena.State.clear_ok _
  · exact Id.Fields.clear_ok ..
  · intro d
    cases d <;> exact .refl _

namespace View

theorem length (h : View d a xs) : a.items.length = xs.length := by
  rw [← h.decoded, List.length_map]

theorem key_set (h : View d a xs) (key : Nat) :
    key ∈ Rows.keys a.index.rows ↔ key ∈ a.items.map Item.key := by
  rw [h.covered, ← h.decoded, prices, List.map_map]; rfl

theorem fewer (h : View d a xs) : a.index.rows.length ≤ xs.length := by
  have sub : Rows.keys a.index.rows ⊆ prices xs := fun {k} hk => (h.covered k).mp hk
  simpa [Rows.keys, prices] using subset_length h.index.sorted.nodup sub

theorem level_of_item {item : Item} (h : View d a xs) (mem : item ∈ a.items) :
    ∃ r ∈ a.index.rows, r.key = item.key :=
  List.mem_map.mp ((h.key_set _).mpr (List.mem_map_of_mem mem))

theorem queue_nonempty {r : Row} (h : View d a xs) (mem : r ∈ a.index.rows) :
    a.queue r.key ≠ [] := by
  obtain ⟨item, live, eq⟩ := List.mem_map.mp ((h.key_set r.key).mp (List.mem_map_of_mem mem))
  intro nil
  have there : item ∈ a.queue r.key := List.mem_filter.mpr ⟨live, by simpa⟩
  rw [nil] at there
  contradiction

theorem top (h : View d a xs) (sorted : Sorted d xs) :
    a.cache.map (fun r => Price.mk r.key) = xs.head?.map Order.price := by
  rw [h.cache]
  cases xs with
  | nil =>
    have empty : a.index.rows = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h.fewer)
    rw [empty, Rows.top_eq_nil.mpr rfl]
    rfl
  | cons x xs =>
    obtain ⟨r, mem, eq⟩ := List.mem_map.mp ((h.covered x.price.val).mpr (by simp [prices]))
    have best : ∀ y ∈ a.index.rows, ahead d r.key y.key := by
      intro y hy
      obtain ⟨o, ho, key⟩ := List.mem_map.mp ((h.covered y.key).mp (List.mem_map_of_mem hy))
      change o.price.val = y.key at key
      rw [eq, ← key]
      rcases List.mem_cons.mp ho with rfl | later
      · simp [ahead]
      have le := (List.pairwise_cons.mp sorted).1 o later
      cases d <;> simp [before, ahead] at le ⊢ <;> exact le
    rw [Rows.top_unique h.index.sorted mem best]
    simp [eq]

end View

namespace Rep

theorem cfgOK (r : Rep cfg b s) : CfgOK cfg := r.policy.1

theorem fit (r : Rep cfg b s) : p.width ≤ sentinel := r.policy.2.2.1

theorem item_count (r : Rep cfg b s) (d : Side) : (b.items d).length = s.size := by
  rw [Impl.items, List.length_append, (r.lane d).length, (r.lane d.flip).length, size_sides]

theorem size (r : Rep cfg b s) : b.orders.size = s.size := by
  rw [(r.orders .buy).size, List.length_map, r.item_count]

theorem id_size (r : Rep cfg b s) : b.ids.length = s.size := by
  simpa [r.item_count] using (r.table .buy).length_eq

theorem levels_le (r : Rep cfg b s) (d : Side) : (b.rows d).length ≤ s.size := by
  rw [Impl.rows, List.length_append, ← size_sides s d]
  exact Nat.add_le_add (r.lane d).fewer (r.lane d.flip).fewer

theorem checked (r : Rep cfg b s) : Impl.checked cfg b = some b := by
  have total := Nat.le_trans (r.levels_le .buy) r.wf.capacity
  rw [Impl.rows, List.length_append] at total
  exact if_pos (Index.forest (r.lane .buy).index (r.lane .sell).index _ total)

theorem bindings (r : Rep cfg b s) (d : Side) :
    ((b.items d).map (fun x => x.order.id)).Perm ((s.side d ++ s.side d.flip).map Order.id) := by
  rw [← (r.lane d).decoded, ← (r.lane d.flip).decoded]
  simp only [Impl.items, List.map_append, List.map_map, Function.comp_def]
  exact .refl _

theorem keys (r : Rep cfg b s) : (b.ids.map Id.Cell.key).Perm s.ids := by
  have ids := (r.table .buy).map Binding.id
  rw [List.map_map, List.map_map] at ids
  exact ids.trans (r.bindings .buy)

theorem slots (r : Rep cfg b s) (d : Side) :
    (b.ids.map Id.Cell.slot).Perm ((b.items d).map Item.slot) := by
  have slots := (r.table d).map Binding.slot
  rw [List.map_map, List.map_map] at slots
  exact slots

theorem distinct (r : Rep cfg b s) (d : Side) :
    ((b.items d).map (fun x => x.order.id)).Nodup := (r.bindings d).symm.nodup (r.wf.sides d).unique

theorem lane_slots (r : Rep cfg b s) (d : Side) :
    ((b.lane d).items.map Item.slot).Nodup := by
  have both := (r.orders d).unique
  rw [Impl.items, List.map_append] at both
  exact (List.pairwise_append.mp both).1

theorem queue_unique (r : Rep cfg b s) (d : Side) (key : Nat) :
    (((b.lane d).queue key).map Item.slot).Nodup :=
  (r.lane_slots d).sublist (List.filter_sublist.map _)

theorem no_dangling {x : Item} (r : Rep cfg b s) (live : x ∈ (b.lane d).items) :
    b.orders.live x.slot ∧ x.slot < p.storage.slots cfg.capacity ∧ x.slot < sentinel := by
  have mem : x.slot ∈ (b.items d).map Item.slot := List.mem_map_of_mem
    (List.mem_append_left _ live)
  exact ⟨(r.orders d).live_iff.mpr mem, (r.orders d).safe r.policy.storage.2 mem⟩

theorem level_safe {x : Row} (r : Rep cfg b s) (live : x ∈ (b.lane d).index.rows) :
    b.levels.live x.slot ∧ x.slot < cfg.capacity ∧ x.slot < sentinel := by
  have mem : x.slot ∈ (b.rows d).map Row.slot := List.mem_map_of_mem
    (List.mem_append_left _ live)
  exact ⟨(r.levels d).live_iff.mpr mem, (r.levels d).safe (Nat.le_sub_one_of_lt r.cfgOK.2.2.2) mem⟩

theorem linked {x : Item} (r : Rep cfg b s) (mem : x ∈ (b.lane d).items) :
    ∃ cell ∈ b.ids, cell.data = x.binding := by
  have live : x ∈ b.items d := List.mem_append_left _ mem
  exact List.mem_map.mp ((r.table d).mem_iff.mpr (List.mem_map_of_mem live))

theorem from_cell {cell : Id.Cell} (r : Rep cfg b s) (mem : cell ∈ b.ids) :
    ∃ d x, x ∈ (b.lane d).items ∧ cell.data = x.binding := by
  obtain ⟨x, live, eq⟩ := List.mem_map.mp ((r.table .buy).mem_iff.mp (List.mem_map_of_mem mem))
  rcases List.mem_append.mp live with bid | ask
  · exact ⟨.buy, x, bid, eq.symm⟩
  exact ⟨.sell, x, ask, eq.symm⟩

theorem fresh {id : Nat} (r : Rep cfg b s) (absent : id ∉ s.ids) :
    ∃ addr, Id.lookup p.ids cfg.capacity b.ids id = some (.miss addr) ∧
      Id.Vacancy p.ids cfg.capacity b.ids id addr :=
  Id.miss_of_fresh r.ids r.cfgOK.2.2.1 r.cfgOK.2.2.2 (fun live => absent (r.keys.mem_iff.mp live))

theorem hit {id : Nat} (r : Rep cfg b s) (present : id ∈ s.ids) :
    ∃ cell ∈ b.ids, cell.key = id ∧ Id.lookup p.ids cfg.capacity b.ids id = some (.hit cell) := by
  obtain ⟨x, mem, rfl⟩ := List.mem_map.mp (r.keys.mem_iff.mpr present)
  exact ⟨x, mem, rfl, Id.hit_of_mem r.ids r.cfgOK.2.2.1 r.cfgOK.2.2.2 mem⟩

theorem disjoint {x y : Row} (r : Rep cfg b s)
    (left : x ∈ (b.lane d).index.rows) (right : y ∈ (b.lane d.flip).index.rows) :
    x.key ≠ y.key := by
  obtain ⟨i, hi, ki⟩ := List.mem_map.mp (((r.lane d).covered _).mp
    (List.mem_map_of_mem (f := Row.key) left))
  obtain ⟨j, hj, kj⟩ := List.mem_map.mp (((r.lane d.flip).covered _).mp
    (List.mem_map_of_mem (f := Row.key) right))
  have sep := (r.wf.sides d).spread i hi j hj
  cases d <;> simp only [before, decide_eq_false_iff_not] at sep <;> omega

/-- The two side-specific masks may address a single dense cell array. -/
theorem shared_cell {x y : Row} (r : Rep cfg b s)
    (left : x ∈ (b.lane d).index.cells) (right : y ∈ (b.lane d.flip).index.cells) :
    Dense.bit p x ≠ Dense.bit p y := by
  have hx := ((r.lane d).index.dense.offset left).1
  have hy := ((r.lane d.flip).index.dense.offset right).1
  intro eq
  exact r.disjoint (d := d) (x := x) (y := y)
    (Index.range_sub _ .dense left) (Index.range_sub _ .dense right) (by rw [← hx, ← hy, eq])

end Rep
end Mazesoba.Storage
