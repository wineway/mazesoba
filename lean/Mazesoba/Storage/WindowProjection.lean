import Mazesoba.Storage.WindowStorage

/-! Connect the circular store to the storage command interpreter. Use
logical offsets as the execution coordinates of the dense image. Changing
coordinates is a refinement map. The C++ step edits the physical store
in place. The sparse tree shapes, leaf links, order pool, ID table and
queues are carried through the map. -/

namespace Mazesoba.Storage.Sliding

variable {p : Policy} {w : Width} {cfg : Config} {b : Impl p cfg.priceWidth} {s : Book}
  {f : Frame} {a : Locations} {i : Store p cfg.priceWidth} {d : Side}
  {rows : Rows} {band : Bands p w}

def atFrame (p : Policy) (f : Frame) := {p with start := f.start, width := f.width}

theorem atFrame_ok (ok : p.OK cfg) (hybrid : p.hybrid = true)
    (fit : f.fits (2^cfg.priceWidth.bits - 1)) : (atFrame p f).OK cfg := by
  have pos : 0 < 2^cfg.priceWidth.bits := Nat.pow_pos (by decide)
  obtain ⟨_, small, last⟩ := fit
  refine ⟨ok.1, ?_, small, fun _ => ?_, ?_, ok.2.2.2.2.2⟩
  · change f.start < _
    omega
  · change f.start + (f.width - 1) < _
    omega
  simp [atFrame, hybrid]

def encode (width : Nat) : List Nat → Bitmap.Image
  | [] => {}
  | x :: xs => (encode width xs).change width true x

theorem encode_ok {xs : List Nat} (unique : xs.Nodup) (width : Nat) :
    (encode width xs).Valid (Bitmap.depth width) (Bitmap.marked xs) := by
  induction xs with
  | nil => exact Bitmap.Image.blank _
  | cons x xs ih =>
    have ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    have edit := Bitmap.Image.change_ok (ih tail) true x
    have add : Bitmap.alter true (Bitmap.marked xs) x = Bitmap.marked (x :: xs) :=
      Bitmap.alter_ok true fresh
    rw [add] at edit
    exact edit

def reuse (f : Frame) (z : Sparse p w) : Sparse (atFrame p f) w :=
  ⟨z.root, z.rows, z.chain⟩

private theorem reuse_ok {z : Sparse p w} (h : z.OK) (f : Frame) : (reuse f z).OK :=
  ⟨h.root, h.count, h.sorted, h.keys, h.linked⟩

def Bands.project (z : Bands p w) (f : Frame) (a : Locations) (xs : Rows) :
    Index (atFrame p f) w :=
  let mid := part a .dense xs
  ⟨reuse f z.low, mid, reuse f z.high, encode f.width (Dense.support (atFrame p f) mid)⟩

theorem project_index (hybrid : p.hybrid = true) (ok : band.OK f a rows)
    (aligned : Aligned f a rows.keys) (sorted : Rows.Strict rows) (bound : Rows.Bounded w rows) :
    (band.project f a rows).OK ∧ (band.project f a rows).rows = rows := by
  have range (z : Zone) : Within (atFrame p f) z (part a z rows) := by
    have h := part_zone aligned (List.Subset.refl _) z
    simpa only [Within, Policy.zone, atFrame, Frame.policy, hybrid] using h
  have dense : Dense.OK (atFrame p f) w (part a .dense rows) :=
    ⟨part_strict sorted .., fun x hx => bound x (List.mem_filter.mp hx).1, range .dense⟩
  refine ⟨⟨reuse_ok ok.low f, ?_, dense, reuse_ok ok.high f, ?_, encode_ok dense.unique _⟩, ?_⟩
  · change Within _ _ band.low.rows
    rw [ok.below]
    exact range _
  · change Within _ _ band.high.rows
    rw [ok.above]
    exact range _
  change band.low.rows ++ part a .dense rows ++ band.high.rows = rows
  rw [ok.below, ok.above]
  exact parts aligned (List.Subset.refl _) sorted

def projectLane (z : Bands p w) (f : Frame) (a : Locations) (side : Lane p w) (xs : Rows) :
    Lane (atFrame p f) w := ⟨side.items, z.project f a xs, side.cache, side.links⟩

theorem project_lane (r : Rep cfg b s) (hybrid : p.hybrid = true) (ok : i.OK b f a) (d : Side) :
    let side := b.lane d
    let proj := projectLane (i.lane d) f a side side.index.rows
    View d proj (s.side d) ∧ proj.index.rows = side.index.rows := by
  have v := r.lane d
  obtain ⟨idx, rows⟩ := project_index hybrid (ok.band d)
    (fun k hk => ok.aligned k (all_live b d hk)) v.index.sorted v.index.bound
  refine ⟨⟨v.decoded, idx, ?_, ?_, ?_⟩, rows⟩
  · simp only [projectLane, rows]
    exact v.covered
  · simp only [projectLane, rows]
    exact v.cache
  intro row mem
  exact v.linked row (rows ▸ mem)

/-- Reconcile the number of live sparse nodes with the arena. Leaf
links and rows belong to the tree model. -/
def resize (arena : Arena.State) (capacity before after : Nat) :=
  if before ≤ after then arena.reserve capacity after else arena.release after

theorem resize_ok {n cap k : Nat} {old : Arena.State} (ok : Arena.State.OK cap old n)
    (room : k ≤ cap) :
    ∃ fresh, resize old cap n k = some fresh ∧ Arena.State.OK cap fresh k := by
  by_cases growth : n ≤ k
  · obtain ⟨fresh, done, valid, _⟩ := Arena.State.reserve_ok ok growth room
    exact ⟨fresh, by rw [resize, if_pos growth, done], valid⟩
  obtain ⟨fresh, done, valid, _⟩ := Arena.State.release_ok ok (Nat.le_of_not_ge growth)
  exact ⟨fresh, by rw [resize, if_neg growth, done], valid⟩

def Store.attach (i : Store p w) (b : Impl p w) (f : Frame) (a : Locations)
    (buy sell : Rows) (arena : Arena.State) : Impl (atFrame p f) w :=
  ⟨projectLane i.bid f a b.bid buy, projectLane i.ask f a b.ask sell,
    b.orders, b.levels, b.ids, b.fields, arena⟩

/-- Read the actual edited trees, slots and bitmap words. Reverse the
bid walk to recover ascending rows for the interpreter. -/
def Store.project (i : Store p w) (capacity : Nat) (b : Impl p w) (f : Frame) (a : Locations) :
    Option (Impl (atFrame p f) w) := do
  let bids ← i.readRows b f .buy
  let asks ← i.readRows b f .sell
  let arena ← resize b.arena (p.capacity w capacity) b.nodeCount (Arena.used i.trees)
  return i.attach b f a bids.reverse asks arena

theorem project_rep (r : Rep cfg b s) (hybrid : p.hybrid = true) (ok : i.OK b f a)
    (fit : f.fits (2^cfg.priceWidth.bits - 1)) :
    ∃ out, i.project cfg.capacity b f a = some out ∧ Rep cfg out s ∧
      out.orders = b.orders ∧ out.levels = b.levels ∧ out.ids = b.ids ∧
      out.fields = b.fields ∧ ∀ d, (out.lane d).index.rows = (b.lane d).index.rows ∧
        (out.lane d).cache = (b.lane d).cache ∧ (out.lane d).links = (b.lane d).links ∧
        (out.lane d).items = (b.lane d).items := by
  have room := (store_budget r hybrid ok f).1
  obtain ⟨arena, done, valid⟩ := resize_ok (k := Arena.used i.trees) r.arena (by omega)
  let out := i.attach b f a b.bid.index.rows b.ask.index.rows arena
  have rows (d : Side) : (out.lane d).index.rows = (b.lane d).index.rows := by
    cases d
    · exact (project_lane r hybrid ok .buy).2
    · exact (project_lane r hybrid ok .sell).2
  have items (d : Side) : (out.lane d).items = (b.lane d).items := by cases d <;> rfl
  have combined (d : Side) : out.items d = b.items d := by simp only [Impl.items, items]
  refine ⟨out, ?_, ?_, rfl, rfl, rfl, rfl, fun d => ⟨rows d, ?_, ?_, items d⟩⟩
  · simp [Store.project, read_store r ok fit.1 fit.2.1, done, Impl.lane, Rows.visit, out]
  · refine ⟨atFrame_ok r.policy hybrid fit, r.wf, ?_, ?_, ?_, r.ids, ?_, r.fields, ?_⟩
    · intro d
      cases d
      · exact (project_lane r hybrid ok .buy).1
      · exact (project_lane r hybrid ok .sell).1
    · intro d
      rw [combined]
      exact r.orders d
    · intro d
      simp only [Impl.rows, rows]
      exact r.levels d
    · have count : out.nodeCount = Arena.used i.trees := by
        simp [out, Store.attach, Impl.nodeCount, Impl.trees, Index.trees, projectLane, Bands.project,
          reuse, Store.trees, atFrame, hybrid, Arena.used]
      rw [count]
      exact valid
    intro d
    rw [combined]
    exact r.table d
  · cases d <;> rfl
  cases d <;> rfl

/-- Conversely a post-command index in logical coordinates determines a
valid physical view at the same head. Both sparse bands are untouched. -/
def physicalSlots (b : Impl p w) (f : Frame) : Cells := fun slot =>
  let k := f.start + Ring.rank f.width f.head slot
  if slot < f.width ∧ k ∈ liveKeys b then some (levelId b k) else none

theorem physical_slots (b : Impl p w) (cut : f.head < f.width) :
    Stored (levelId b) f (resident f (liveKeys b)) (physicalSlots b f) := by
  intro pos id
  constructor
  · simp only [physicalSlots]
    split
    · next h =>
      have inside := Ring.rank_lt cut h.1
      intro yes
      refine ⟨_, List.mem_filter.mpr ⟨h.2, ?_⟩, ?_, Option.some.inj yes⟩
      · simp [covered, inside]
      rw [Frame.slot, Nat.add_sub_cancel_left, Ring.pos_rank cut h.1]
    intro eq
    contradiction
  rintro ⟨k, mem, rfl, rfl⟩
  have ⟨live, inside⟩ := List.mem_filter.mp mem
  have small : f.slot k < f.width := by
    simp [covered] at inside
    exact Ring.pos_lt cut (by omega)
  simp [physicalSlots, slot_key cut inside, small, live]

def physicalBands (f : Frame) (z : Index p w) : Bands p w :=
  ⟨z.low, z.high, encode f.width ((resident f z.rows.keys).map f.slot)⟩

def physical (b : Impl p w) (f : Frame) : Store p w :=
  ⟨physicalSlots b f, physicalBands f b.bid.index, physicalBands f b.ask.index⟩

theorem physical_bands {z : Index p w} (ok : z.OK) (hybrid : p.hybrid = true)
    (cut : f.head < f.width) (start : p.start = f.start) (width : p.width = f.width) :
    (physicalBands f z).OK f f.route z.rows := by
  have same (zone : Zone) : part (initial p).route zone z.rows = part f.route zone z.rows := by
    apply List.filter_congr
    intro x _
    have eq : ((initial p).route x.key).zone = (f.route x.key).zone := by
      simp only [initial, Frame.route, start, width]
      split <;> repeat' split
      all_goals rfl
    rw [eq]
  have old := fixed_bands ok hybrid
  refine ⟨ok.low, ok.high, old.below.trans (same _), old.above.trans (same _), encode_ok ?_ _⟩
  apply List.pairwise_map.mpr
  apply (ok.sorted.nodup.filter (covered f)).imp_of_mem
  intro k j hk hj diff eq
  apply diff
  rw [← slot_key cut (List.mem_filter.mp hk).2, eq, slot_key cut (List.mem_filter.mp hj).2]

theorem physical_ok (r : Rep cfg b s) (hybrid : p.hybrid = true) (cut : f.head < f.width)
    (start : p.start = f.start) (width : p.width = f.width) :
    (physical b f).OK b f f.route := by
  refine ⟨fun _ _ => rfl, physical_slots b cut, ?_⟩
  intro d
  cases d
  · exact physical_bands (r.lane .buy).index hybrid cut start width
  · exact physical_bands (r.lane .sell).index hybrid cut start width

/-- On a real move the next command receives the edited forest at the
new bounds. A stationary frame takes the original state directly. -/
def reframe (cfg : Config) (p : Policy) (f g : Frame) (b : Impl (atFrame p f) cfg.priceWidth) :
    Option (Impl (atFrame p g) cfg.priceWidth) :=
  if h : f = g then some (h ▸ b)
  else do
    let changed ← (physical b f).edit b f g
    changed.project cfg.capacity b g (relocate f g f.route)

theorem reframe_same (b : Impl (atFrame p f) cfg.priceWidth) :
    reframe cfg p f f b = some b := by simp [reframe]

theorem reframe_step {b : Impl (atFrame p f) cfg.priceWidth} {goal : Nat}
    (r : Rep cfg b s) (hybrid : p.hybrid = true)
    (fit : f.fits (2^cfg.priceWidth.bits - 1))
    (safe : goal + (f.width - 1) ≤ 2^cfg.priceWidth.bits - 1) :
    let g := step f goal (liveKeys b)
    ∃ next, reframe cfg p f g b = some next ∧ Rep cfg next s := by
  have old := physical_ok (f := f) r hybrid fit.1 rfl rfl
  obtain ⟨store, done, valid⟩ := edit_store r old fit.1 goal
  obtain ⟨out, proj, rep, _⟩ := project_rep r hybrid valid (step_fits fit safe _)
  intro g
  by_cases h : f = g
  · have stay : ∀ j, f = j → ∃ next, reframe cfg p f j b = some next ∧ Rep cfg next s := by
      rintro _ rfl
      exact ⟨b, reframe_same _, r⟩
    exact stay g h
  exact ⟨out, by rw [reframe, dif_neg h, done]; exact proj, rep⟩

end Mazesoba.Storage.Sliding
