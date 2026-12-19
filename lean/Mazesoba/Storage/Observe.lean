import Mazesoba.Storage.Queues

namespace Mazesoba.Storage

variable {p : Policy} {w : Width} {cfg : Config} {b : Impl p cfg.priceWidth}
  {s : Book} {d : Side} {x : Item} {id : Nat}

namespace Impl

def records (b : Impl p w) :=
  b.bid.items.map (Prod.mk Side.buy) ++ b.ask.items.map (Prod.mk Side.sell)

def readSlot (b : Impl p w) (slot : Nat) : Option (Side × Item) :=
  if b.orders.live slot then b.records.find? (fun pair => pair.2.slot == slot) else none

/-- A missing level or invalid slot is a fault (outer none). An unknown
ID is a successful query returning the inner none. -/
def find (cfg : Config) (b : Impl p cfg.priceWidth) (id : Nat) : Option (Option Entry) :=
  match Id.lookupUsing b.fields.count p cfg.capacity b.ids id (mixId id) with
  | none => none
  | some (.miss _) => some none
  | some (.hit cell) =>
    match b.readSlot cell.slot with
    | none => none
    | some (side, item) =>
      match (b.lane side).index.fetch item.key with
      | some (some row) =>
        if b.levels.live row.slot then
          some (some ⟨side.byte, ⟨id, ⟨row.key⟩, item.order.qty⟩⟩)
        else none
      | _ => none

def best (b : Impl p w) (d : Side) := (b.lane d).cache.map (fun row => Price.mk row.key)

def visit (b : Impl p w) : Option Book :=
  match b.visitSide .buy, b.visitSide .sell with
  | some bids, some asks => some ⟨bids, asks⟩
  | _, _ => none

def metadata (cfg : Config) (b : Impl p cfg.priceWidth) := header cfg b.orders.size

def snapshot (cfg : Config) (b : Impl p cfg.priceWidth) : Option Snapshot :=
  b.visit.map (fun s => ⟨metadata cfg b, s.entries⟩)

end Impl

theorem record_mem (b : Impl p w) (d : Side) (x : Item) :
    (d,x) ∈ b.records ↔ x ∈ (b.lane d).items := by cases d <;> simp [Impl.records, Impl.lane]

theorem read_slot (r : Rep cfg b s) (mem : x ∈ (b.lane d).items) :
    b.readSlot x.slot = some (d,x) := by
  have unique : (b.records.map (fun pair => pair.2.slot)).Nodup := by
    simpa [Impl.records, Impl.items, Impl.lane, Side.flip, Function.comp_def] using
      (r.orders .buy).unique
  rw [Impl.readSlot, if_pos (r.no_dangling mem).1]
  exact find_key unique ((record_mem ..).mpr mem)

theorem entry_mem (r : Rep cfg b s) (mem : x ∈ (b.lane d).items) :
    (⟨d.byte,x.order⟩ : Entry) ∈ s.entries := by
  have there : x.order ∈ s.side d := by
    rw [← (r.lane d).decoded]; exact List.mem_map_of_mem mem
  cases d
  · exact List.mem_append_left _ (List.mem_map_of_mem there)
  · exact List.mem_append_right _ (List.mem_map_of_mem there)

theorem fetch_level (r : Rep cfg b s) (mem : x ∈ (b.lane d).items) :
    ∃ row ∈ (b.lane d).index.rows, row.key = x.key ∧
      (b.lane d).index.fetch x.key = some (some row) := by
  obtain ⟨row, live, eq⟩ := (r.lane d).level_of_item mem
  have bound := (r.lane d).index.bound _ live
  rw [eq] at bound
  exact ⟨row, live, eq, by rw [Index.fetch_ok (r.lane d).index bound,
    (Rows.find_key_iff (r.lane d).index.sorted).mpr ⟨live,eq⟩]⟩

theorem find_ok (r : Rep cfg b s) (id : Nat) : Impl.find cfg b id = some (s.find id) := by
  by_cases live : id ∈ s.ids
  · obtain ⟨cell, mem, rfl, hit⟩ := r.hit live
    obtain ⟨d, item, present, key⟩ := r.from_cell mem
    obtain ⟨row, level, eq, whereAt⟩ := fetch_level r present
    have slot : cell.slot = item.slot := congrArg Binding.slot key
    have idEq : cell.key = item.order.id := congrArg Binding.id key
    have result : s.find cell.key = some ⟨d.byte, item.order⟩ := by
      have unique := ((wf_iff_layout ..).mp r.wf).1.unique
      rw [idEq]
      exact find_key unique (entry_mem r present)
    rw [Impl.find, Id.Fields.ordinary r.fields r.ids, hit, result]
    simp only [slot, read_slot r present, whereAt, (r.level_safe level).1, if_true, idEq, eq]
    rfl
  · obtain ⟨a, miss, _⟩ := r.fresh live
    have result : s.find id = none := by
      apply List.find?_eq_none.mpr
      intro e mem eq
      exact live ((entry_ids s) ▸ (List.mem_map.mpr ⟨e, mem, eq_of_beq eq⟩))
    simp [Impl.find, Id.Fields.ordinary r.fields r.ids, miss, result]

structure Observes (cfg : Config) {p : Policy} (b : Impl p cfg.priceWidth) (s : Book) : Prop where
  size : b.orders.size = s.size
  capacity : (Impl.metadata cfg b).capacity = cfg.capacity
  empty : (b.orders.size == 0) = s.isEmpty
  best : ∀ d, b.best d = s.best d
  find : ∀ id, Impl.find cfg b id = some (s.find id)
  visit : b.visit = some s
  meta : Impl.metadata cfg b = header cfg s.size
  capture : Impl.snapshot cfg b = some (Mazesoba.capture cfg s)

theorem observe_rep (r : Rep cfg b s) : Observes cfg b s := by
  have visit : b.visit = some s := by rw [Impl.visit, visit_side r, visit_side r]; rfl
  have meta : Impl.metadata cfg b = header cfg s.size := by rw [Impl.metadata, r.size]
  exact ⟨r.size, rfl, by rw [r.size]; rfl,
    fun side => (r.lane side).top (r.wf.sides side).ownSorted, find_ok r,
    visit, meta, by rw [Impl.snapshot, meta, visit]; rfl⟩

end Mazesoba.Storage
