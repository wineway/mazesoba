import Lean
import Mazesoba

/-! This module is run as a separate job after building the complete proof
library. The required roots prevent an omitted import from silently shrinking
the audit. Theorem checking itself uses the Lean kernel. -/

#print axioms Mazesoba.step_iff_legal
#print axioms Mazesoba.accepted_conserves
#print axioms Mazesoba.accepted_priority
#print axioms Mazesoba.restore_iff_valid
#print axioms Mazesoba.Words.widths_agree
#print axioms Mazesoba.checkpoint_history
#print axioms Mazesoba.Storage.shared_array_layout
#print axioms Mazesoba.Storage.Blocks.cachedValid_eq
#print axioms Mazesoba.Storage.SharedPool.acquireTailFirst_eq
#print axioms Mazesoba.Storage.SharedPool.releaseWithRoom_eq
#print axioms Mazesoba.Storage.Fifo.empty_after_unlink
#print axioms Mazesoba.Storage.Fifo.head_prev
#print axioms Mazesoba.Storage.SharedPool.acquire_ok
#print axioms Mazesoba.Storage.SharedPool.release_ok
#print axioms Mazesoba.Storage.shared_blocks_refine
#print axioms Mazesoba.Storage.shared_flat_equivalent
#print axioms Mazesoba.Storage.init_rep
#print axioms Mazesoba.Storage.get_level_allocates
#print axioms Mazesoba.Storage.Rep.node_layout
#print axioms Mazesoba.Storage.Fifo.traverse
#print axioms Mazesoba.Storage.observe_rep
#print axioms Mazesoba.Storage.Id.Fields.add_valid
#print axioms Mazesoba.Storage.Id.Fields.remove_valid
#print axioms Mazesoba.Storage.Id.Fields.lookup_ok
#print axioms Mazesoba.Storage.Id.Fields.maker_ok
#print axioms Mazesoba.Storage.Node.lower_rank
#print axioms Mazesoba.Storage.Tree.Root.put_leaves
#print axioms Mazesoba.Storage.Tree.Root.remove_leaves
#print axioms Mazesoba.Storage.Tree.Root.visit_ok
#print axioms Mazesoba.Storage.Tree.Root.best_ok
#print axioms Mazesoba.Storage.Bitmap.Image.stop_first
#print axioms Mazesoba.Storage.Bitmap.Image.change_ok
#print axioms Mazesoba.Storage.Index.pop_best
#print axioms Mazesoba.Storage.Dense.image_ring
#print axioms Mazesoba.Storage.Bitmap.pop_circular
#print axioms Mazesoba.Storage.Sliding.nearest_travel
#print axioms Mazesoba.Storage.Sliding.relocate_ok
#print axioms Mazesoba.Storage.Sliding.catch_up
#print axioms Mazesoba.Storage.Sliding.migration_refines
#print axioms Mazesoba.Storage.Sliding.step_visit
#print axioms Mazesoba.Storage.Sliding.edit_tree
#print axioms Mazesoba.Storage.Sliding.pool_budget
#print axioms Mazesoba.Storage.Sliding.fixed_store
#print axioms Mazesoba.Storage.Sliding.step_refines
#print axioms Mazesoba.Storage.Sliding.adaptive_store_refines
#print axioms Mazesoba.Storage.Sliding.maintain_fits
#print axioms Mazesoba.Storage.Sliding.maintenance_refines
#print axioms Mazesoba.Storage.Sliding.Tracker.complete_eq
#print axioms Mazesoba.Storage.Sliding.tracked_partition
#print axioms Mazesoba.Storage.Sliding.tracked_refines
#print axioms Mazesoba.Storage.Sliding.project_rep
#print axioms Mazesoba.Storage.Sliding.reframe_step
#print axioms Mazesoba.Storage.Sliding.manual_continue
#print axioms Mazesoba.Storage.Sliding.rollback_tracked
#print axioms Mazesoba.Storage.Sliding.migrate_tracked
#print axioms Mazesoba.Storage.Sliding.tracked_restart
#print axioms Mazesoba.Storage.concrete_ok
#print axioms Mazesoba.Storage.exec_refines_step
#print axioms Mazesoba.Storage.no_late_rejection
#print axioms Mazesoba.Storage.restore_refines
#print axioms Mazesoba.Storage.Staged.plan_exact
#print axioms Mazesoba.Storage.homeCandidate_first
#print axioms Mazesoba.Storage.resolveHint_safe
#print axioms Mazesoba.Storage.prefetch_trace_safe
#print axioms Mazesoba.Storage.Sliding.tracked_prefetch_safe
#print axioms Mazesoba.Storage.readyTrace_correct
#print axioms Mazesoba.Storage.apply_ready
#print axioms Mazesoba.Storage.ready_partition
#print axioms Mazesoba.Storage.cross_policy_restart
#print axioms Mazesoba.Storage.default_book

-- Pin the public contracts as well as checking for the names below.
section
open Mazesoba Mazesoba.Words
variable {cfg a b : Config} {s : Book} {cs : List Command}

example (wf : WF cfg s) (c : Command) (out : Outcome) :
    step cfg s c = out ↔ Legal cfg s c out := step_iff_legal wf c out

example (wf : WF cfg s) (fits : ∀ c ∈ cs, Fits cfg c) :
    WF cfg (run cfg s cs).1 ∧ ∀ obs, History cfg s cs obs ↔ run cfg s cs = obs :=
  log_correct wf fits

example (snap : Snapshot) : (restore cfg empty snap).1 = .none ↔ ValidSnapshot cfg snap :=
  restore_iff_valid cfg snap

example (cap : a.capacity = b.capacity) (wa : WF a s) (wb : WF b s)
    (fa : ∀ c ∈ cs, Fits a c) (fb : ∀ c ∈ cs, Fits b c) :
    wRun (encodeBook a s) (cs.map (encodeCommand a)) =
      wRun (encodeBook b s) (cs.map (encodeCommand b)) := widths_agree cap wa wb fa fb

example (pre : List Command) (blocks : List (List Command)) (wf : WF cfg s)
    (fits : ∀ c ∈ pre ++ blocks.flatten, Fits cfg c) :
    let p := wRun (encodeBook cfg s) (pre.map (encodeCommand cfg))
    let checkpoint := restore cfg empty (capture cfg p.1)
    let q := runReady cfg checkpoint.2 blocks
    let joined := (q.1, p.2 ++ q.2)
    checkpoint = (.none, p.1) ∧ WF cfg joined.1 ∧
      resultCount joined.2 = (pre ++ blocks.flatten).length ∧
      (∀ obs, History cfg s (pre ++ blocks.flatten) obs ↔ joined = obs) ∧
      joined = wRun (encodeBook cfg s)
        ((pre ++ blocks.flatten).map (encodeCommand cfg)) :=
  checkpoint_history pre blocks wf fits

end

section
open Mazesoba Mazesoba.Storage Mazesoba.Words

variable {cfg : Config} {p q : Policy} {b : Impl p cfg.priceWidth} {s : Book}
  {c : Command} {w : Width} {xs : List Command}

example (ok : p.OK cfg) : Rep cfg (Impl.init p cfg) empty := init_rep ok

example (start width : Nat) : (defaultPolicy start width).storage = .flat := rfl

example (start width n : Nat) : (defaultPolicy start width).storage.slots n = n := rfl

example (n : Nat) : (OrderStorage.shared 0).slots n = min ((5*n+1)/2) (2^32-1) := rfl

example {a : Blocks.Arena} {n : Nat} {live : List Nat} (ok : Blocks.Arena.OK n a live)
    (small : n ≤ sentinel) (room : live.length < n) (full : a.unused = Blocks.width n)
    (busy : a.empty = []) :
    ∃ i, a.bits.best .sell (Blocks.width n) = some i ∧ i ∈ a.support n ∧
      ∀ j ∈ a.support n, i ≤ j :=
  Blocks.Arena.borrow_ok ok small room full busy

example {os : OrderPool} {live : List Nat} {tail : Option Nat}
    (ok : OrderPool.OK p.storage cfg.capacity os live) (valid : p.OK cfg)
    (room : live.length < cfg.capacity) (linked : ∀ t, tail = some t → t ∈ live) :
    ∃ slot out, os.acquire cfg.capacity tail = some (slot, out) ∧
      OrderPool.OK p.storage cfg.capacity out (slot :: live) ∧
      slot ∉ live ∧ slot < p.storage.slots cfg.capacity :=
  OrderPool.acquire_ok ok valid.storage room linked

example {os : OrderPool} {live : List Nat} {x : Nat}
    (ok : OrderPool.OK p.storage cfg.capacity os live) (mem : x ∈ live) :
    ∃ out, os.release x = some out ∧
      OrderPool.OK p.storage cfg.capacity out (live.erase x) := OrderPool.release_ok ok mem

example {k : Nat} (r : Rep cfg b s) (uses : p.storage = .shared k)
    (batch : Batch) (fits : ∀ c ∈ xs, Fits cfg c) :
    let expected := run cfg s xs
    ∃ out pool, applyReady cfg b batch xs = ⟨expected.2, some out⟩ ∧
      Rep cfg out expected.1 ∧ Observes cfg out expected.1 ∧
      out.orders = .shared pool ∧ pool.count = expected.1.size ∧
      (∀ d, SharedPool.OK ((OrderStorage.shared k).slots cfg.capacity) pool
        ((out.items d).map Item.slot)) ∧
      (∀ obs, History cfg s xs obs ↔ expected = obs) :=
  shared_blocks_refine r uses batch fits

example {k : Nat} (ok : p.OK cfg) (uses : p.storage = .shared k)
    (batch : Batch) (fits : ∀ c ∈ xs, Fits cfg c) :
    let flat := {p with storage := OrderStorage.flat}
    let expected := run cfg empty xs
    ∃ a z, applyReady cfg (.init p cfg) batch xs = ⟨expected.2, some a⟩ ∧
      applyReady cfg (.init flat cfg) batch xs = ⟨expected.2, some z⟩ ∧
      Rep cfg a expected.1 ∧ Rep cfg z expected.1 ∧
      a.orders.size = z.orders.size ∧ (∀ d, a.best d = z.best d) ∧
      (∀ id, Impl.find cfg a id = Impl.find cfg z id) ∧
      a.visit = z.visit ∧ Impl.snapshot cfg a = Impl.snapshot cfg z :=
  shared_flat_equivalent ok uses batch fits

example (r : Rep cfg b s) : Observes cfg b s := observe_rep r

example {d : Side} {row : Row} (r : Rep cfg b s) (live : row ∈ (b.lane d).index.rows) :
    let slots := ((b.lane d).queue row.key).map Item.slot
    let q := (b.lane d).links.get row.slot
    q.next.walk slots slots.length q.next.start = some slots ∧
      q.prev.walk slots.reverse slots.length q.prev.start = some slots.reverse :=
  Fifo.traverse ((r.lane d).linked _ live) (r.queue_unique d _)

example (r : Rep cfg b s) (id : Nat) :
    Impl.find cfg b id = some (s.find id) ∧ b.visit = some s ∧
    Impl.snapshot cfg b = some (capture cfg s) :=
  ⟨(observe_rep r).find id, (observe_rep r).visit, (observe_rep r).capture⟩

example {n : Nat} {table : Id.Table} (ok : Id.OK p.ids n table) (id hash : Nat) :
    Id.lookupWith p n table id hash = Id.lookupHash p.ids n table id hash :=
  Id.lookup_equiv ok id hash

example (r : Rep cfg b s) (id hash : Nat) :
    Id.lookupUsing b.fields.count p cfg.capacity b.ids id hash =
      Id.lookupHash p.ids cfg.capacity b.ids id hash :=
  Id.Fields.lookup_ok r.fields r.ids id hash

example (r : Rep cfg b s) {x : Id.Cell} (live : x ∈ b.ids) :
    Id.makerUsing b.fields.count p cfg.capacity b.ids x.key x.slot
      (b.fields.saved x.slot) = some x :=
  Id.Fields.maker_ok r.fields r.ids r.cfgOK.2.2.1 r.cfgOK.2.2.2 live

example {m : Maker} {n : Nat} {table : Id.Table} {f : Id.Fields} {x : Id.Cell}
    (v : Id.Fields.Valid m n table f) (high : n < 2^32) (room : table.length < n)
    (live : x.addr.Inside (.grouped m) n) (free : x.slot ∉ table.map Id.Cell.slot) :
    ∃ out, Id.Fields.add m n f x = some out ∧ Id.Fields.Valid m n (x :: table) out :=
  Id.Fields.add_valid v high room live free

example {m : Maker} {n : Nat} {table : Id.Table} {f : Id.Fields} {x : Id.Cell}
    (v : Id.Fields.Valid m n table f) (high : n < 2^32)
    (ok : Id.Sane (.grouped m) n table) (mem : x ∈ table) :
    ∃ out, Id.Fields.remove m n f x = some out ∧ Id.Fields.Valid m n (table.erase x) out :=
  Id.Fields.remove_valid v high ok mem

example (t : Target) (bytes : Nat → Nat) (tag i : Nat) :
    (Id.tagMask t bytes tag).testBit i = true ↔ i < 12 ∧ bytes i = tag :=
  Id.tagMask_iff t bytes tag i

example {keys : List Nat} {cap key : Nat} (fit : keys.length ≤ cap)
    (sorted : Node.Sorted keys) (bounds : ∀ k ∈ keys, k < 2^w.bits)
    (query : key < 2^w.bits) (stale : Nat → Nat) :
    Node.lower p w cap key keys stale = Node.rank key keys :=
  Node.lower_rank fit sorted bounds query p stale

example {m k : Nat} {z y : Tree.Root m k} {hit : Bool} {i : Nat}
    (hd : 2 ≤ m) (ok : z.OK) (done : z.put i hit = some y) :
    Tree.LeafEdit z.shape.leaves y.shape.leaves := Tree.Root.put_leaves hd ok done

example {m k i : Nat} {z y : Tree.Root m k} (hd : 2 ≤ m) (ok : z.OK)
    (done : z.remove i = some y) :
    Tree.LeafEdit y.shape.leaves z.shape.leaves := Tree.Root.remove_leaves hd ok done

example {z : Sparse p w} (h : z.OK) (d : Side) :
    z.root.visit z.chain z.rows d = some (Rows.visit d z.rows) := Sparse.visit_ok h d

example {z : Sparse p w} (h : z.OK) (d : Side) :
    z.root.best z.chain z.rows d = some (Rows.top d z.rows) := Sparse.best_ok h d

example {z : Sparse p w} {x : Row} (h : z.OK) (bound : x.key < 2^w.bits) :
    ∃ out, z.put x = some out ∧ out.OK ∧ out.rows = Sparse.write x z.rows ∧
      z.root.shape.nodes + (if z.root.shape.used = 2*p.kind.degree w then 2 else 0) ≤
        out.root.shape.nodes := Sparse.put_ok h bound

example {a : Bitmap.Image} {m : Bitmap.Mark} {width : Nat}
    (valid : a.Valid (Bitmap.depth width) m) (set : Bool) (x : Nat) :
    (a.change width set x).Valid (Bitmap.depth width) (Bitmap.alter set m x) :=
  Bitmap.Image.change_ok valid set x

example {z : Index p w} (h : z.OK) :
    ∀ i, i < Bitmap.depth p.width → ∀ j,
      z.image.read i j = Bitmap.word (Bitmap.marked (Dense.support p z.cells)) i j := h.marks

example {z : Index p w} {d : Side} {x : Row} (h : z.OK)
    (fit : p.width ≤ sentinel) (best : Rows.top d z.rows = some x) :
    ∃ out, z.remove x (some d) = some out ∧ out.OK ∧ out.rows = Rows.erase x.key z.rows ∧
      out.readAfter d x = some (Rows.top d out.rows) := Index.pop_best h fit best

open Sliding in
example {f : Frame} {i : Store p cfg.priceWidth} {a : Locations}
    (r : Rep cfg b s) (hybrid : p.hybrid = true) (ok : i.OK b f a)
    (cut : f.head < f.width) (fit : f.width ≤ sentinel) (goal : Nat) :
    let g := Sliding.step f goal (liveKeys b)
    ∃ out, i.edit b f g = some out ∧ out.OK b g (relocate f g a) ∧
      Arena.used out.trees + 2 ≤ p.capacity cfg.priceWidth cfg.capacity ∧
      (∀ side, (out.readRows b g side).bind List.head? = (b.lane side).cache ∧
        out.orders b g side = some (s.side side)) :=
  step_refines r hybrid ok cut fit goal

open Sliding in
example {f : Frame} {i : Store p cfg.priceWidth} {a : Locations}
    (r : Rep cfg b s) (hybrid : p.hybrid = true) (ok : i.OK b f a)
    (fit : f.fits (2^cfg.priceWidth.bits - 1)) :
    ∃ out, i.project cfg.capacity b f a = some out ∧ Rep cfg out s ∧
      out.orders = b.orders ∧ out.levels = b.levels ∧ out.ids = b.ids ∧
      out.fields = b.fields ∧ ∀ d, (out.lane d).index.rows = (b.lane d).index.rows ∧
        (out.lane d).cache = (b.lane d).cache ∧ (out.lane d).links = (b.lane d).links ∧
        (out.lane d).items = (b.lane d).items := project_rep r hybrid ok fit

open Sliding in
example {opts : Settings} {z : Tracked p cfg.priceWidth} (r : Rep cfg z.book s)
    (valid : z.OK cfg opts) (batch : Batch) (spans : List (List Command))
    (fits : ∀ c ∈ spans.flatten, Fits cfg c) :
    ∃ out, dispatchTracked cfg opts z (spans.flatMap (plan batch)) =
        ⟨(run cfg s spans.flatten).2, some out⟩ ∧
      Rep cfg out.book (run cfg s spans.flatten).1 ∧ out.OK cfg opts ∧
      out.state opts = reference cfg opts s (z.state opts) spans.flatten := by
  rw [tracked_partition]
  exact tracked_refines r valid fits

open Sliding in
example {opts : Settings} {z : Tracked p cfg.priceWidth} (r : Rep cfg z.book s)
    (valid : z.OK cfg opts) (snap : Snapshot)
    (failed : (Mazesoba.restore cfg s snap).1 ≠ .none) :
    ∃ next, restoreTracked cfg opts z snap = some ((Mazesoba.restore cfg s snap).1, next) ∧
      Rep cfg next.book s ∧ next.OK cfg opts ∧ next.frame = z.frame ∧ next.tracker = z.tracker :=
  rollback_tracked r valid snap failed

example {key : Nat} (r : Rep cfg b s) (room : s.size < cfg.capacity)
    (fits : key < 2^cfg.priceWidth.bits) (d : Side) :
    let cap := p.capacity cfg.priceWidth cfg.capacity
    ∃ a, getLevel cfg b d key = some a ∧ Created cfg b d key a ∧
      let peak := a.index.nodes + (b.lane d.flip).index.nodes
      b.nodeCount + b.upfront d key ≤ peak ∧ peak + 2 ≤ cap ∧
      ∀ (pool : Pool) (live : List Nat), Pool.OK cap pool live → live.length = b.nodeCount →
        ∀ k, k ≤ peak - b.nodeCount →
          ∃ slots next, Arena.acquireMany cap k pool = some (slots, next) ∧
            slots.length = k ∧ Pool.OK cap next (slots ++ live) ∧
            ∀ slot ∈ slots, slot < cap ∧ slot < sentinel := get_level_allocates r room fits d

example (r : Rep cfg b s) (slots : List Nat) (perm : slots.Perm b.arena.live) :
    let forest := Arena.layout b.trees slots
    forest.map Arena.Placement.tree = b.trees ∧ forest.flatMap Arena.Placement.slots = slots ∧
      slots.Nodup ∧ ∀ a ∈ forest, a.OK ∧
        ∀ slot ∈ a.slots, b.arena.pool.live slot ∧ slot < sentinel := r.node_layout slots perm

example (r : Rep cfg b s) :
    b.arena.pool.size = b.nodeCount ∧
    ∀ i ∈ b.arena.live, b.arena.pool.live i ∧
      i < p.capacity cfg.priceWidth cfg.capacity ∧ i < sentinel :=
  ⟨r.arena.size, fun _ live => Arena.State.address r.arena
    (Arena.addressable p _ r.cfgOK.2.2.2) live⟩

example : Contract (concrete cfg p) (Rep cfg) retained := concrete_ok cfg p

example (r : Rep cfg b s) (fits : Fits cfg c) :
    ∃ out, exec cfg b c = ⟨(step cfg s c).trades, some (out, (step cfg s c).result)⟩ ∧
      Rep cfg out (step cfg s c).book := exec_refines_step r fits

example (r : Rep cfg b s) (fits : Fits cfg c) (sent : (exec cfg b c).trades ≠ []) :
    ∃ out result, (exec cfg b c).answer = some (out, result) ∧ result.code = .accepted ∧
      Rep cfg out (step cfg s c).book := no_late_rejection r fits sent

example (r : Rep cfg b s) (snap : Snapshot) :
    ∃ out, Storage.restore cfg b snap = some ((Mazesoba.restore cfg s snap).1, out) ∧
      Rep cfg out (Mazesoba.restore cfg s snap).2 := restore_refines r snap

example (batch : Batch) : prepare batch xs = xs.map hashOf := prepare_ok batch xs

example (batch : Batch) (on : batch.prefetchSupported) (staged : batch.schedule.staged)
    (large : 32 ≤ xs.length) :
    plan batch xs = ((xs.drop 8).take 8).map (fun c => Work.hint (.group (hashOf c))) ++
      Staged.timeline (batch.schedule == .threeStage) xs :=
  Staged.plan_exact batch xs on staged large

example (batch : Batch) (off : batch.prefetchSupported = false) :
    plan batch xs = direct xs := unsupported_plan batch xs off

example (level y : Nat) (prev next : Option Nat) :
    Address.level y ∈ linkTargets level prev next ↔
      y = level ∧ (prev = none ∨ next = none) := level_iff ..

example (r : Rep cfg b s) (op : Hint) :
    ∀ a ∈ resolveHint cfg b op, Address.Safe cfg b a := resolveHint_safe r op

example (r : Rep cfg b s) (batch : Batch) (fits : ∀ c ∈ xs, Fits cfg c) :
    Execution.Safe (resolveHint cfg) (executeWork cfg) (Address.Safe cfg) b
      (Execution.dispatch (resolveHint cfg) (executeWork cfg) b (plan batch xs)).trace :=
  prefetch_trace_safe r batch fits

example (batch : Batch) (ok : batch.allowed p.ids) :
    (readyTrace cfg b batch xs).map Execution.report = some (runExec cfg b xs) :=
  readyTrace_report cfg b batch xs ok

example (batch : Batch) (spans : List (List Command)) :
    series cfg b batch spans = runExec cfg b spans.flatten := Storage.ready_partition cfg b batch spans

example (r : Rep cfg b s) (valid : q.OK cfg) (a z : Batch)
    (pre : List Command) (spans : List (List Command))
    (fits : ∀ c ∈ pre ++ spans.flatten, Fits cfg c) :
    let first := run cfg s pre
    let last := run cfg first.1 spans.flatten
    let joined := (last.1, first.2 ++ last.2)
    ∃ src snap dst uninterrupted out,
      applyReady cfg b a pre = ⟨first.2, some src⟩ ∧
      Rep cfg src first.1 ∧ Impl.snapshot cfg src = some snap ∧
      Storage.restore cfg (.init q cfg) snap = some (.none, dst) ∧
      Rep cfg dst first.1 ∧
      applyReady cfg src a spans.flatten = ⟨last.2, some uninterrupted⟩ ∧
      series cfg dst z spans = ⟨last.2, some out⟩ ∧
      Rep cfg uninterrupted last.1 ∧ Rep cfg out last.1 ∧
      Observes cfg uninterrupted last.1 ∧ Observes cfg out last.1 ∧
      resultCount joined.2 = (pre ++ spans.flatten).length ∧
      (∀ obs, History cfg s (pre ++ spans.flatten) obs ↔ joined = obs) ∧
      joined = wRun (encodeBook cfg s) ((pre ++ spans.flatten).map (encodeCommand cfg)) :=
  cross_policy_restart r valid a z pre spans fits

end

open Lean

run_cmd do
  let roots := #[
    ``Mazesoba.empty_wf, ``Mazesoba.flatten_group, ``Mazesoba.group_flatten,
    ``Mazesoba.group_canonical, ``Mazesoba.cancel_unknown, ``Mazesoba.cancel_reuse,
    ``Mazesoba.Example.five_commands, ``Mazesoba.enqueue_fifo, ``Mazesoba.sweep_prefix,
    ``Mazesoba.sweep_maximal, ``Mazesoba.sweep_remainder, ``Mazesoba.maker_prefix,
    ``Mazesoba.capacity_iff, ``Mazesoba.room_after_fill, ``Mazesoba.reject_atomic,
    ``Mazesoba.cancel_exact, ``Mazesoba.accepted_conserves, ``Mazesoba.accepted_priority,
    ``Mazesoba.step_wf, ``Mazesoba.step_iff_legal, ``Mazesoba.unique_step,
    ``Mazesoba.restore_iff_valid, ``Mazesoba.restore_capture,
    ``Mazesoba.restore_failure_unchanged, ``Mazesoba.restore_success,
    ``Mazesoba.log_correct, ``Mazesoba.every_prefix, ``Mazesoba.run_append,
    ``Mazesoba.restart_prefix, ``Mazesoba.prefetch_inert, ``Mazesoba.ready_partition,
    ``Mazesoba.exactly_one_result, ``Mazesoba.Words.decode_step,
    ``Mazesoba.Words.sweep_safe, ``Mazesoba.Words.capture_count_fits,
    ``Mazesoba.Words.remaining_le, ``Mazesoba.Words.decode_run, ``Mazesoba.Words.encoded_run,
    ``Mazesoba.Words.widths_agree, ``Mazesoba.Words.cross_width_restore,
    ``Mazesoba.checkpoint_history,
    ``Mazesoba.Storage.OrderStorage.bounds, ``Mazesoba.Storage.Policy.OK.storage,
    ``Mazesoba.Storage.shared_bounds, ``Mazesoba.Storage.shared_array_layout,
    ``Mazesoba.Storage.Blocks.cachedValid_eq, ``Mazesoba.Storage.Blocks.valid_bit,
    ``Mazesoba.Storage.Blocks.Mask.byte, ``Mazesoba.Storage.Blocks.Mask.first_set,
    ``Mazesoba.Storage.Blocks.Mask.take, ``Mazesoba.Storage.Blocks.Mask.open_block,
    ``Mazesoba.Storage.Blocks.Mask.release, ``Mazesoba.Storage.Blocks.Arena.Tracks.best,
    ``Mazesoba.Storage.Blocks.Arena.Tracks.write, ``Mazesoba.Storage.Blocks.Arena.OK.live,
    ``Mazesoba.Storage.Blocks.Arena.OK.stack_safe, ``Mazesoba.Storage.Blocks.Arena.take_ok,
    ``Mazesoba.Storage.Blocks.Arena.start_ok, ``Mazesoba.Storage.Blocks.Arena.release_ok,
    ``Mazesoba.Storage.Blocks.Arena.borrow_ok, ``Mazesoba.Storage.Blocks.Arena.acquire_ok,
    ``Mazesoba.Storage.Blocks.Arena.same_block, ``Mazesoba.Storage.SharedPool.clear_ok,
    ``Mazesoba.Storage.SharedPool.reset_ok, ``Mazesoba.Storage.SharedPool.OK.sole_vacancy,
    ``Mazesoba.Storage.SharedPool.reservedMaskZero, ``Mazesoba.Storage.SharedPool.acquireTailFirst_eq,
    ``Mazesoba.Storage.SharedPool.releaseWithRoom_eq, ``Mazesoba.Storage.SharedPool.OK.live_iff,
    ``Mazesoba.Storage.SharedPool.acquire_ok,
    ``Mazesoba.Storage.SharedPool.release_ok, ``Mazesoba.Storage.OrderPool.init_ok,
    ``Mazesoba.Storage.OrderPool.OK.safe, ``Mazesoba.Storage.OrderPool.acquire_ok,
    ``Mazesoba.Storage.OrderPool.release_ok, ``Mazesoba.Storage.order_tail_live,
    ``Mazesoba.Storage.Rep.shared_layout, ``Mazesoba.Storage.shared_blocks_refine,
    ``Mazesoba.Storage.shared_flat_equivalent,
    ``Mazesoba.Storage.Pool.clear_ok, ``Mazesoba.Storage.Pool.OK.live_iff,
    ``Mazesoba.Storage.Pool.OK.safe, ``Mazesoba.Storage.Pool.acquire_ok,
    ``Mazesoba.Storage.Pool.release_ok, ``Mazesoba.Storage.Chain.walk,
    ``Mazesoba.Storage.Chain.walk_reverse, ``Mazesoba.Storage.Chain.splice,
    ``Mazesoba.Storage.Chain.splice_back, ``Mazesoba.Storage.Chain.unlink,
    ``Mazesoba.Storage.Chain.free_stack, ``Mazesoba.Storage.Pointers.read_set,
    ``Mazesoba.Storage.Pointers.walk_eq, ``Mazesoba.Storage.Fifo.neighbors,
    ``Mazesoba.Storage.Fifo.empty_after_unlink, ``Mazesoba.Storage.Fifo.push_ok,
    ``Mazesoba.Storage.Fifo.head_prev, ``Mazesoba.Storage.Fifo.unlink_ok,
    ``Mazesoba.Storage.Fifo.traverse, ``Mazesoba.Storage.push_links,
    ``Mazesoba.Storage.unlink_links, ``Mazesoba.Storage.still_live,
    ``Mazesoba.Storage.peek_head, ``Mazesoba.Storage.Ring.pos_mask,
    ``Mazesoba.Storage.Ring.rank_mask, ``Mazesoba.Storage.IdPolicy.sizes,
    ``Mazesoba.Storage.IdPolicy.saved_home, ``Mazesoba.Storage.IdPolicy.grouped_home,
    ``Mazesoba.Storage.Id.lookup_ok, ``Mazesoba.Storage.Id.Linear.erase_ok,
    ``Mazesoba.Storage.Id.erase_ok, ``Mazesoba.Storage.Id.counter_insert,
    ``Mazesoba.Storage.Id.counter_erase, ``Mazesoba.Storage.Id.counter_bound,
    ``Mazesoba.Storage.Id.saved_vacancy, ``Mazesoba.Storage.Id.maker_ok,
    ``Mazesoba.Storage.Id.three_bytes, ``Mazesoba.Storage.Id.hint_erase,
    ``Mazesoba.Storage.Id.hint_new, ``Mazesoba.Storage.Id.slot_probe,
    ``Mazesoba.Storage.Id.mask_equivalence, ``Mazesoba.Storage.Id.tagMask_iff,
    ``Mazesoba.Storage.Id.counters_inert, ``Mazesoba.Storage.Id.clear_first,
    ``Mazesoba.Storage.Id.lanes_ok, ``Mazesoba.Storage.Id.first_lane,
    ``Mazesoba.Storage.Id.active_lane, ``Mazesoba.Storage.Id.free_equiv,
    ``Mazesoba.Storage.Id.Counters.walk_ok, ``Mazesoba.Storage.Id.Counters.add,
    ``Mazesoba.Storage.Id.Counters.sub, ``Mazesoba.Storage.Id.Fields.clear_valid,
    ``Mazesoba.Storage.Id.Fields.add_valid, ``Mazesoba.Storage.Id.Fields.remove_valid,
    ``Mazesoba.Storage.Id.Fields.probe, ``Mazesoba.Storage.Id.Fields.lookup,
    ``Mazesoba.Storage.Id.Fields.maker, ``Mazesoba.Storage.Id.Fields.clear_ok,
    ``Mazesoba.Storage.Id.Fields.reserve_ok, ``Mazesoba.Storage.Id.Fields.release_ok,
    ``Mazesoba.Storage.Id.Fields.lookup_ok, ``Mazesoba.Storage.Id.Fields.maker_ok,
    ``Mazesoba.Storage.Id.probe_equiv, ``Mazesoba.Storage.Id.lookup_equiv,
    ``Mazesoba.Storage.Id.maker_equiv, ``Mazesoba.Storage.Node.scalar_rank,
    ``Mazesoba.Storage.Node.load_safe, ``Mazesoba.Storage.Node.avx512_rank,
    ``Mazesoba.Storage.Node.sign_flip, ``Mazesoba.Storage.Node.packed_injective,
    ``Mazesoba.Storage.Node.avx2_rank, ``Mazesoba.Storage.Node.neon_rank,
    ``Mazesoba.Storage.Node.lex_price, ``Mazesoba.Storage.Node.split_rank,
    ``Mazesoba.Storage.Node.lower_rank, ``Mazesoba.Storage.Node.interval_fits,
    ``Mazesoba.Storage.Node.shift_correct, ``Mazesoba.Storage.Node.paired_shift,
    ``Mazesoba.Storage.Node.split_shift, ``Mazesoba.Storage.Node.insert_ok,
    ``Mazesoba.Storage.Node.erase_ok, ``Mazesoba.Storage.Kind.geometry,
    ``Mazesoba.Storage.Tree.expand_ok, ``Mazesoba.Storage.Tree.balance_ok,
    ``Mazesoba.Storage.Tree.Root.prepare_ok, ``Mazesoba.Storage.Tree.Root.put_ok,
    ``Mazesoba.Storage.Tree.Root.contract_ok, ``Mazesoba.Storage.Tree.Root.remove_ok,
    ``Mazesoba.Storage.Tree.guide_boundary, ``Mazesoba.Storage.Tree.route_guides,
    ``Mazesoba.Storage.Tree.locate_rank, ``Mazesoba.Storage.Tree.internal_split,
    ``Mazesoba.Storage.Tree.payload_cut, ``Mazesoba.Storage.Tree.leaf_median,
    ``Mazesoba.Storage.Tree.predecessor_replace, ``Mazesoba.Storage.Tree.rotate_right,
    ``Mazesoba.Storage.Tree.rotate_left, ``Mazesoba.Storage.Tree.direct_leaf,
    ``Mazesoba.Storage.Tree.leaf_only, ``Mazesoba.Storage.Tree.walk_ok,
    ``Mazesoba.Storage.Tree.linked_slots, ``Mazesoba.Storage.Tree.leaf_split,
    ``Mazesoba.Storage.Tree.leaf_merge, ``Mazesoba.Storage.Tree.grow_leaves,
    ``Mazesoba.Storage.Tree.Root.put_leaves, ``Mazesoba.Storage.Tree.internal_balance,
    ``Mazesoba.Storage.Tree.leaf_balance, ``Mazesoba.Storage.Tree.repair_leaves,
    ``Mazesoba.Storage.Tree.shrink_leaves, ``Mazesoba.Storage.Tree.Root.contract_leaves,
    ``Mazesoba.Storage.Tree.Root.remove_leaves, ``Mazesoba.Storage.Fifo.splice_ok,
    ``Mazesoba.Storage.Tree.ChainState.fresh_ok, ``Mazesoba.Storage.Tree.ChainState.insert_ok,
    ``Mazesoba.Storage.Tree.ChainState.unlink_ok, ``Mazesoba.Storage.Tree.ChainState.common_first,
    ``Mazesoba.Storage.Tree.ChainState.expanded, ``Mazesoba.Storage.Tree.ChainState.shrunk,
    ``Mazesoba.Storage.Tree.Root.add_leaf, ``Mazesoba.Storage.Tree.Root.drop_leaf,
    ``Mazesoba.Storage.Tree.plan_leaves, ``Mazesoba.Storage.Tree.blocks_ends,
    ``Mazesoba.Storage.Tree.ChainState.endpoint_ok, ``Mazesoba.Storage.Tree.ChainState.visit_ok,
    ``Mazesoba.Storage.Tree.Root.best_ok, ``Mazesoba.Storage.Tree.Root.visit_ok,
    ``Mazesoba.Storage.Index.read_after,
    ``Mazesoba.Storage.Tree.extreme_ok, ``Mazesoba.Storage.Sparse.find_ok,
    ``Mazesoba.Storage.Sparse.put_ok, ``Mazesoba.Storage.Sparse.erase_ok,
    ``Mazesoba.Storage.Sparse.pop_ok, ``Mazesoba.Storage.Sparse.visit_ok,
    ``Mazesoba.Storage.Sparse.best_ok, ``Mazesoba.Storage.Arena.spare,
    ``Mazesoba.Storage.Arena.addressable, ``Mazesoba.Storage.Arena.root_split,
    ``Mazesoba.Storage.Arena.descent, ``Mazesoba.Storage.Arena.release_many,
    ``Mazesoba.Storage.Arena.State.clear_ok, ``Mazesoba.Storage.Arena.State.reserve_ok,
    ``Mazesoba.Storage.Arena.State.release_ok, ``Mazesoba.Storage.Arena.State.address,
    ``Mazesoba.Storage.Tree.Root.leaf_bound, ``Mazesoba.Storage.Fifo.OK.target,
    ``Mazesoba.Storage.Arena.assign_ok, ``Mazesoba.Storage.Arena.layout_ok,
    ``Mazesoba.Storage.Arena.resolve_link, ``Mazesoba.Storage.Rep.node_layout,
    ``Mazesoba.Storage.Bitmap.summary, ``Mazesoba.Storage.Bitmap.alter_ok,
    ``Mazesoba.Storage.Bitmap.depth_bounds, ``Mazesoba.Storage.Bitmap.best_ok,
    ``Mazesoba.Storage.Bitmap.pop_ok, ``Mazesoba.Storage.Bitmap.visit_ok,
    ``Mazesoba.Storage.Bitmap.edit_bit, ``Mazesoba.Storage.Bitmap.word_alter,
    ``Mazesoba.Storage.Bitmap.Image.stop_first, ``Mazesoba.Storage.Bitmap.Image.propagate_ok,
    ``Mazesoba.Storage.Bitmap.Image.change_ok,
    ``Mazesoba.Storage.Bitmap.level_count, ``Mazesoba.Storage.Bitmap.layout,
    ``Mazesoba.Storage.Bitmap.address_safe, ``Mazesoba.Storage.Bitmap.selected_safe,
    ``Mazesoba.Storage.Bitmap.Image.best_ok, ``Mazesoba.Storage.Bitmap.Image.pop_ok,
    ``Mazesoba.Storage.Bitmap.Image.visit_ok, ``Mazesoba.Storage.Dense.read_all,
    ``Mazesoba.Storage.Dense.Tracks.add, ``Mazesoba.Storage.Dense.Tracks.remove,
    ``Mazesoba.Storage.dense_safe, ``Mazesoba.Storage.dense_sub,
    ``Mazesoba.Storage.Dense.insert_bit, ``Mazesoba.Storage.Dense.erase_bit,
    ``Mazesoba.Storage.Dense.cell_safe,
    ``Mazesoba.Storage.Dense.turn_lt,
    ``Mazesoba.Storage.Dense.overlap_right,
    ``Mazesoba.Storage.Dense.overlap_left,
    ``Mazesoba.Storage.Dense.reuse_right,
    ``Mazesoba.Storage.Dense.reuse_left,
    ``Mazesoba.Storage.Bitmap.around_mem,
    ``Mazesoba.Storage.Bitmap.around_order,
    ``Mazesoba.Storage.Bitmap.pop_circular,
    ``Mazesoba.Storage.Dense.decode_ring,
    ``Mazesoba.Storage.Dense.ring_order,
    ``Mazesoba.Storage.Dense.ring_visit,
    ``Mazesoba.Storage.Dense.image_ring,
    ``Mazesoba.Storage.Dense.ring_pop,
    ``Mazesoba.Storage.Sliding.travel_spec,
    ``Mazesoba.Storage.Sliding.endpoints,
    ``Mazesoba.Storage.Sliding.progress,
    ``Mazesoba.Storage.Sliding.step_fits,
    ``Mazesoba.Storage.Sliding.transfer_right,
    ``Mazesoba.Storage.Sliding.transfer_left,
    ``Mazesoba.Storage.Sliding.relocate_ok,
    ``Mazesoba.Storage.Sliding.unchanged,
    ``Mazesoba.Storage.Sliding.one_each,
    ``Mazesoba.Storage.Sliding.potential_bound,
    ``Mazesoba.Storage.Sliding.decrease,
    ``Mazesoba.Storage.Sliding.catch_up,
    ``Mazesoba.Storage.Sliding.parts,
    ``Mazesoba.Storage.Sliding.dense_location,
    ``Mazesoba.Storage.Sliding.read_ok,
    ``Mazesoba.Storage.Sliding.migration_preserves_rows,
    ``Mazesoba.Storage.Sliding.unique_keys,
    ``Mazesoba.Storage.Sliding.joint_sorted,
    ``Mazesoba.Storage.Sliding.nearest_eq,
    ``Mazesoba.Storage.Sliding.extrema_cover,
    ``Mazesoba.Storage.Sliding.nearest_travel,
    ``Mazesoba.Storage.Sliding.cell_exclusive,
    ``Mazesoba.Storage.Sliding.migration_refines,
    ``Mazesoba.Storage.Sliding.same_slot,
    ``Mazesoba.Storage.Sliding.split_edges,
    ``Mazesoba.Storage.Sliding.edit_cells,
    ``Mazesoba.Storage.Sliding.edit_mask,
    ``Mazesoba.Storage.Sliding.visit_cells,
    ``Mazesoba.Storage.Sliding.step_visit,
    ``Mazesoba.Storage.Sliding.step_separation,
    ``Mazesoba.Storage.Sliding.band_change,
    ``Mazesoba.Storage.Sliding.near_edge,
    ``Mazesoba.Storage.Sliding.edit_tree,
    ``Mazesoba.Storage.Sliding.entry_balance,
    ``Mazesoba.Storage.Sliding.pool_budget,
    ``Mazesoba.Storage.Sliding.rows_sub,
    ``Mazesoba.Storage.Sliding.level_id,
    ``Mazesoba.Storage.Sliding.edit_bands,
    ``Mazesoba.Storage.Sliding.edit_store,
    ``Mazesoba.Storage.Sliding.read_store,
    ``Mazesoba.Storage.Sliding.store_refines,
    ``Mazesoba.Storage.Sliding.store_entries,
    ``Mazesoba.Storage.Sliding.store_budget,
    ``Mazesoba.Storage.Sliding.step_refines,
    ``Mazesoba.Storage.Sliding.adaptive_store_refines,
    ``Mazesoba.Storage.Sliding.fixed_bands,
    ``Mazesoba.Storage.Sliding.fixed_store,
    ``Mazesoba.Storage.Sliding.midpoint_safe,
    ``Mazesoba.Storage.Sliding.center_safe,
    ``Mazesoba.Storage.Sliding.sample_safe,
    ``Mazesoba.Storage.Sliding.observe_safe,
    ``Mazesoba.Storage.Sliding.one_step,
    ``Mazesoba.Storage.Sliding.maintain_fits,
    ``Mazesoba.Storage.Sliding.pause,
    ``Mazesoba.Storage.Sliding.rejected,
    ``Mazesoba.Storage.Sliding.idle,
    ``Mazesoba.Storage.Sliding.countdown,
    ``Mazesoba.Storage.Sliding.zero_width,
    ``Mazesoba.Storage.Sliding.maintenance_refines,
    ``Mazesoba.Storage.Sliding.Tracker.start_ok,
    ``Mazesoba.Storage.Sliding.Tracker.update_ok,
    ``Mazesoba.Storage.Sliding.Tracker.sample_eq,
    ``Mazesoba.Storage.Sliding.Tracker.tick_ok,
    ``Mazesoba.Storage.Sliding.Tracker.decode_ticks,
    ``Mazesoba.Storage.Sliding.Tracker.tick_eq,
    ``Mazesoba.Storage.Sliding.Tracker.complete_eq,
    ``Mazesoba.Storage.Sliding.atFrame_ok,
    ``Mazesoba.Storage.Sliding.encode_ok,
    ``Mazesoba.Storage.Sliding.project_index,
    ``Mazesoba.Storage.Sliding.project_lane,
    ``Mazesoba.Storage.Sliding.resize_ok,
    ``Mazesoba.Storage.Sliding.project_rep,
    ``Mazesoba.Storage.Sliding.physical_slots,
    ``Mazesoba.Storage.Sliding.physical_bands,
    ``Mazesoba.Storage.Sliding.physical_ok,
    ``Mazesoba.Storage.Sliding.reframe_same,
    ``Mazesoba.Storage.Sliding.reframe_step,
    ``Mazesoba.Storage.Sliding.begin_ok,
    ``Mazesoba.Storage.Sliding.reframe_maintain,
    ``Mazesoba.Storage.Sliding.invalid_target,
    ``Mazesoba.Storage.Sliding.manual_refines,
    ``Mazesoba.Storage.Sliding.manual_continue,
    ``Mazesoba.Storage.Sliding.restore_tracked,
    ``Mazesoba.Storage.Sliding.rollback_tracked,
    ``Mazesoba.Storage.Sliding.migrate_tracked,
    ``Mazesoba.Storage.Sliding.tracked_restart,
    ``Mazesoba.Storage.Sliding.prices_step,
    ``Mazesoba.Storage.Sliding.completed_eq,
    ``Mazesoba.Storage.Sliding.tracked_direct,
    ``Mazesoba.Storage.Sliding.tracked_partition,
    ``Mazesoba.Storage.Sliding.tracked_refines,
    ``Mazesoba.Storage.Index.tree_only, ``Mazesoba.Storage.Index.read_best,
    ``Mazesoba.Storage.Index.visit_ok, ``Mazesoba.Storage.Index.put_ok,
    ``Mazesoba.Storage.Index.remove_ok, ``Mazesoba.Storage.Index.pop_best,
    ``Mazesoba.Storage.Index.forest, ``Mazesoba.Storage.Rep.shared_cell,
    ``Mazesoba.Storage.Rep.no_dangling, ``Mazesoba.Storage.Rep.level_safe,
    ``Mazesoba.Storage.Rep.queue_unique, ``Mazesoba.Storage.Rep.levels_le,
    ``Mazesoba.Storage.View.queues, ``Mazesoba.Storage.read_queue, ``Mazesoba.Storage.init_rep,
    ``Mazesoba.Storage.observe_rep, ``Mazesoba.Storage.get_level_ok,
    ``Mazesoba.Storage.get_level_allocates, ``Mazesoba.Storage.Item.link_fifo,
    ``Mazesoba.Storage.rest_ok, ``Mazesoba.Storage.trim_charge, ``Mazesoba.Storage.remove_ok,
    ``Mazesoba.Storage.apply_cancel, ``Mazesoba.Storage.maker_removed,
    ``Mazesoba.Storage.head_reduced, ``Mazesoba.Storage.loop_ok, ``Mazesoba.Storage.concrete_ok,
    ``Mazesoba.Storage.residual_addr, ``Mazesoba.Storage.finish_ok, ``Mazesoba.Storage.execute_ok,
    ``Mazesoba.Storage.exec_refines_step, ``Mazesoba.Storage.exec_legal,
    ``Mazesoba.Storage.no_late_rejection, ``Mazesoba.Storage.previous_ok,
    ``Mazesoba.Storage.spread_ok, ``Mazesoba.Storage.load_entries_ok,
    ``Mazesoba.Storage.restore_refines, ``Mazesoba.Storage.restore_unchanged,
    ``Mazesoba.Storage.migrate, ``Mazesoba.Storage.mix_pack, ``Mazesoba.Storage.hash_lane,
    ``Mazesoba.Storage.prepare_ok, ``Mazesoba.Storage.tail_invalid, ``Mazesoba.Storage.Buffers.swap,
    ``Mazesoba.Storage.block_ok, ``Mazesoba.Storage.blocks_ok, ``Mazesoba.Storage.plan_ok,
    ``Mazesoba.Storage.stageHint_ok, ``Mazesoba.Storage.consumeStages_ok, ``Mazesoba.Storage.stagedBlocks_ok,
    ``Mazesoba.Storage.unsupported_plan, ``Mazesoba.Storage.Staged.plan_exact,
    ``Mazesoba.Storage.candidate_safe, ``Mazesoba.Storage.links_safe,
    ``Mazesoba.Storage.homeCandidate_first, ``Mazesoba.Storage.homeCandidate_safe,
    ``Mazesoba.Storage.level_iff, ``Mazesoba.Storage.neighbor_iff, ``Mazesoba.Storage.order_target,
    ``Mazesoba.Storage.matched_links, ``Mazesoba.Storage.mismatch_skips_links,
    ``Mazesoba.Storage.resolveHint_safe, ``Mazesoba.Storage.Execution.erase,
    ``Mazesoba.Storage.Execution.complete, ``Mazesoba.Storage.Execution.dispatch_safe,
    ``Mazesoba.Storage.prefetch_trace_safe, ``Mazesoba.Storage.readyTrace_correct,
    ``Mazesoba.Storage.Sliding.tracked_prefetch_safe, ``Mazesoba.Storage.readyTrace_allowed,
    ``Mazesoba.Storage.readyTrace_report,
    ``Mazesoba.Storage.prefetch_safe, ``Mazesoba.Storage.dispatch_direct,
    ``Mazesoba.Storage.apply_ready, ``Mazesoba.Storage.exec_append,
    ``Mazesoba.Storage.ready_partition, ``Mazesoba.Storage.run_refines,
    ``Mazesoba.Storage.ready_refines, ``Mazesoba.Storage.every_prefix,
    ``Mazesoba.Storage.cross_policy_restart, ``Mazesoba.Storage.default_book]
  let env ← getEnv
  for file in ← System.FilePath.walkDir "Mazesoba" do
    if file.extension != some "lean" then continue
    let mod := (String.intercalate "." (file.withExtension "").components).toName
    if (env.getModuleIdx? mod).isNone then throwError "module omitted from Mazesoba.lean: {mod}"
  unless roots.toList.Nodup do throwError "duplicate theorem in the audit"
  for name in roots do
    unless (env.find? name).any (·.isTheorem) do
      throwError "missing theorem {name}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  -- Share the visited set across roots. Each dependency is traversed once
  -- with the same kernel environment and allowlist as #print axioms.
  let mut audited : CollectAxioms.State := {}
  let mut count := 0
  for (name, info) in env.constants do
    let inLibrary := (env.getModuleIdxFor? name).any fun idx =>
      (`Mazesoba).isPrefixOf env.header.moduleNames[idx.toNat]!
    unless inLibrary || (`Mazesoba).isPrefixOf (privateToUserName name) do continue
    -- The compiler adds unsafe specializations of core list loops to the
    -- environment. These internal code generation artifacts cannot justify a proof.
    if info.isUnsafe && name.isInternal then continue
    if let .axiomInfo _ := info then throwError "undeclared assumption {name}"
    audited := ((CollectAxioms.collect name).run env).run audited |>.2
    for ax in audited.axioms do
      unless allowed.contains ax do throwError "{name} depends on {ax}"
    if info.isTheorem then count := count + 1
  if count < roots.size then throwError "incomplete audit"
  logInfo m!"Checked {roots.size} required theorems and audited {count} theorem declarations"
