import Mazesoba.Storage.History

/-! Executable policy substitutions and fault controls. Sparse projections
allow exercising the largest supported capacities without allocating
billions of buckets. -/

open Mazesoba Mazesoba.Storage

namespace PolicyCheck

abbrev Test := Except String

def order (id : Nat) (d : Side) (key qty : Nat) : Command :=
  .limit ⟨d.byte, ⟨id, ⟨key⟩, ⟨qty⟩⟩⟩

def colliders :=
  ((List.range 1024).filter fun i => mixId i % 32 == 31).take 20

def testCase (cfg : Config) (storage : OrderStorage) (p : Policy) (batch : Batch) : Test Unit := do
  let center := if cfg.priceWidth = .w64 then 2^63 else 2^64
  let lot := if cfg.qtyWidth = .w64 then 1 else 2^70
  -- All 16 makers hash to the last group. Four wrap to group zero.
  let seed := (colliders.take 16).zipIdx.map fun (id,i) =>
    order id .sell (center - 80 + (i / 2) * 23) (lot*2)
  let a := run cfg empty seed
  let origin := {defaultPolicy (center-3) 7 with storage}
  let source := applyReady cfg (.init origin cfg) {} seed
  let some b := source.answer | throw "source execution fault"
  let some snap := Impl.snapshot cfg b | throw "source capture fault"
  unless a.1.size = 16 && snap = capture cfg a.1 && source.events = a.2 do
    throw "invalid full-book setup"
  let some (.none, next) := Storage.restore cfg (.init p cfg) snap | throw "policy restore fault"
  unless Impl.snapshot cfg next = some snap do throw "policy migration mismatch"
  let atId := fun i : Nat => colliders[i]?.getD 0
  if p.ids ≠ .linear then
    unless next.fields.count 3 = 4 && Id.overflow p.ids cfg.capacity next.ids 3 = 4 do
      throw "missing wrapped displacements"
    for x in next.ids do
      unless next.fields.saved x.slot = Id.hint p.ids cfg.capacity x do
        throw "restored maker hint mismatch"
  let suffix := [
    order (atId 16) .buy (center - 81) lot,
    .cancel (atId 0),
    order (atId 14) .buy (center + 100) lot,
    order (atId 0) .sell (center + 100) lot,
    order (atId 18) .buy (center - 80) lot,
    .cancel (atId 17), .cancel (atId 14), order (atId 14) .sell center (2*lot),
    order (atId 19) .buy (center + 100) (40*lot),
    .cancel (atId 19), order (atId 19) .sell center lot,
    order (atId 1) .buy center lot]
  if p.ids ≠ .linear then
    -- A full staged span after restart exercises the reloaded FIFO links
    -- and the same slots again after draining and refilling the book.
    let cmds := suffix ++ seed ++ suffix
    let expected := run cfg a.1 cmds
    for schedule in [Schedule.twoStage, .threeStage] do
      let some replay := readyTrace cfg next {batch with schedule} cmds | throw "staged policy"
      let some out := replay.report.answer | throw "staged dispatch fault"
      unless replay.report.events == expected.2 &&
          Impl.snapshot cfg out = some (capture cfg expected.1) do throw "staged restart"
  let expected := run cfg a.1 suffix
  let actual := series cfg next batch [[], suffix.take 9, [], suffix.drop 9]
  let some out := actual.answer | throw "policy execution fault"
  unless expected.1 = empty && actual.events = expected.2 &&
      Impl.snapshot cfg out = some (capture cfg expected.1) do throw "policy trace mismatch"
  unless out.orders.size == 0 && out.levels.size == 0 && out.ids.isEmpty &&
      out.nodeCount == 0 && out.arena.pool.size == 0 do
    throw "unreleased resources"
  if p.ids ≠ .linear then
    for g in [:p.ids.groups cfg.capacity] do
      unless out.fields.count g = 0 do throw "stale overflow count"

def migrations : List (OrderStorage × OrderStorage) :=
  [(.flat, .shared 0), (.shared 0, .flat), (.shared 0, .shared 0),
   (.shared 0, .shared 16), (.shared 16, .shared 19)]

def matrix : Test Nat := do
  unless colliders.length = 20 do throw "short collision stream"
  let mut count := 0
  for w in [Width.w64, .w128] do
    for q in [Width.w64, .w128] do
      let cfg : Config := ⟨2,3,w,q,16⟩
      let center := if w = .w64 then 2^63 else 2^64
      for kind in [Kind.bplus, .btree] do
        for hybrid in [false, true] do
          for ids in [IdPolicy.linear, .grouped .byId, .grouped .bySlot, .grouped .homeLane,
              .grouped .bucket] do
            for t in [Target.scalar, .avx2, .avx512, .neon] do
              let p : Policy :=
                {hybrid, kind, ids, search := t, masked := t == .avx512,
                 split := w == .w128, start := if hybrid then center - 64 else 0,
                 width := if hybrid then 129 else 0}
              let batch : Batch := {target := t, schedule := if hybrid then .staggered else .block}
              for (src, dst) in migrations do
                match testCase cfg src {p with storage := dst} batch with
                | .ok _ => count := count+1
                | .error err => throw s!"{repr cfg} {repr p} {repr src} → {repr dst} {err}"
  return count

/-- Two prices open blocks 0 and 1, and the third must borrow a lane.
A lost bitmap or a mask that hides the live head must cause a fault. -/
def shared : Test Unit := do
  let cfg := defaultCfg 4
  let p : Policy := {storage := .shared 0}
  let seed := [order 0 .sell 10 1, order 1 .sell 11 1]
  let some b := (runExec cfg (.init p cfg) seed).answer | throw "shared setup"
  let .shared pool := b.orders | throw "unexpected flat storage"
  unless pool.limit == 10 && pool.arena.unused == 2 && pool.live 0 && pool.live 8 &&
      !(pool.live 10) && !(pool.live sentinel) && (pool.release 10).isNone do
    throw "short final order block"
  let third := order 2 .sell 12 1
  let some (borrowed, _) := (exec cfg b third).answer | throw "missing shared lane"
  unless borrowed.orders.live 1 do throw "wrong partial block"
  let lost := {pool.arena with bits := {}}
  let noBit := {b with orders := .shared {pool with arena := lost}}
  unless (exec cfg noBit third).answer.isNone do throw "ignored missing partial bit"
  let wrong := {pool.arena with free := pool.arena.free.insert 0 255}
  let hidden := {b with orders := .shared {pool with arena := wrong}}
  unless (exec cfg hidden (.cancel 0)).answer.isNone do throw "ignored missing order slot"
  let compact : Policy := {storage := .shared 4}
  let full := seed ++ [third, order 3 .sell 13 1]
  let some q := (runExec cfg (.init compact cfg) full).answer | throw "compact setup"
  let some (reduced, _) := (exec cfg q (.cancel 1)).answer | throw "deferred release"
  let .shared h := reduced.orders | throw "missing compact storage"
  unless h.vacancy == some 1 && !h.live 1 && (h.release 1).isNone do
    throw "deferred address live"
  let some (flushed, _) := (exec cfg reduced (.cancel 0)).answer | throw "vacancy flush"
  let .shared a := flushed.orders | throw "missing flushed storage"
  unless a.vacancy.isNone && a.arena.mask 0 == 3 &&
      a.arena.bits.best .sell 1 == some 0 do throw "deferred mask mismatch"
  let some (next, _) := (exec cfg reduced (order 1 .sell 10 1)).answer | throw "vacancy reuse"
  unless next.orders.live 1 && next.orders.size == 4 do throw "lost reserved slot"

def large : Test Unit := do
  for (n, budget) in [(1, 3), (35, 88), (1000000, 2500000), (1717986917, sentinel - 2),
      (1717986918, sentinel), (1717986919, sentinel), (sentinel, sentinel)] do
    unless (OrderStorage.shared 0).slots n == budget do throw "automatic order budget"
  let cfg : Config := ⟨38, 38, .w128, .w128, sentinel⟩
  let start := 2^128 - sentinel
  let id := 0x65768ab95889ba95
  let high := 2^64 - 1
  unless mixId id = 2^32 && IdPolicy.linear.groups sentinel = 2^33 do
    throw "missing extra home bit"
  -- A hole just before the 33-bit home must stay empty. A truncated
  -- saved hash would move this entry, breaking the next lookup.
  let cell : Id.Cell := ⟨⟨2^32, 0⟩, id, 1⟩
  unless Id.Linear.shift sentinel [cell] (2^32-1) (2^32) 2 = some [cell] do
    throw "backward shift lost the 33rd home bit"
  unless (IdPolicy.grouped .bucket).home sentinel high ≥ 2^20 do
    throw "test bucket fits the hint"
  let rows := [order 0 .sell start 1, order id .sell (start+1) 2,
    order high .sell (2^128-1) 3, .cancel 0, order 0 .buy (2^128-1) 5]
  for ids in [IdPolicy.linear, .grouped .bucket] do
    let p : Policy := {ids, start, width := sentinel, search := .avx2, split := true}
    let mut b := Impl.init p cfg
    let mut s := empty
    for c in rows do
      let ref := step cfg s c
      let r := exec cfg b c
      let some (next, result) := r.answer | throw "large capacity fault"
      unless r.trades = ref.trades && result = ref.result &&
          Impl.snapshot cfg next = some (capture cfg ref.book) do throw "large capacity mismatch"
      s := ref.book
      b := next
    unless s = empty do throw "failed large-capacity sweep"

/-- Fault controls distinguish an empty book from a missing slot or an
unprepared lane. A broken maker lookup still records the trade sent first. -/
def faults : Test Unit := do
  for kind in [Kind.bplus, .btree] do
    let cfg := defaultCfg 2
    let policy : Policy := {hybrid := false, kind}
    let some full := (runExec cfg (.init policy cfg)
      [order 0 .sell 10 1, order 1 .sell 11 1]).answer | throw "leaf setup"
    let tree := full.ask.index.high
    let q := tree.chain.links
    let missing := {q with next := {q.next with start := none}}
    let bad := {tree with chain := {tree.chain with links := missing}}
    let broken := {full with ask := {full.ask with index := {full.ask.index with high := bad}}}
    unless bad.best .sell = none && (exec cfg broken (.cancel 0)).answer.isNone do
      throw "missing first leaf was treated as an empty range"
    let missing := {q with prev := {q.prev with start := none}}
    let noLast := {tree with chain := {tree.chain with links := missing}}
    unless noLast.best .buy = none do throw "missing last leaf was ignored"
    if kind == .bplus then
      let cycle : Fifo :=
        ⟨q.next.set q.next.start q.next.start, q.prev.set q.prev.start q.prev.start⟩
      let looped := {tree with chain := {tree.chain with links := cycle}}
      unless (looped.visit .sell).isNone && (looped.visit .buy).isNone do
        throw "cyclic leaf chain was traversed"
  let cfg := defaultCfg 1
  let b := Impl.init (defaultPolicy 0 0) cfg
  let some (live, _) := (exec cfg b (order 0 .sell 10 1)).answer | throw "fault setup"
  let broken := {live with ids := []}
  let consumed := exec cfg broken (order 1 .buy 10 1)
  unless consumed.answer.isNone && consumed.trades = [⟨0, 1, ⟨10⟩, ⟨1⟩⟩] do
    throw "missing maker did not preserve the emitted prefix"
  let brokenPool := {live with arena := {live.arena with pool := .clear}}
  unless (exec cfg brokenPool (.cancel 0)).answer.isNone do throw "invalid node release"
  let noHead := {live with ask := {live.ask with links := {}}}
  unless (exec cfg noHead (order 1 .buy 10 1)).answer.isNone do throw "missing queue head"
  let queue := live.ask.links.get 0
  let cycle := {queue with next := queue.next.set (some 0) (some 0)}
  let cyclic := {live with ask := {live.ask with links := live.ask.links.put 0 cycle}}
  unless cyclic.visit.isNone do throw "cyclic queue was accepted"
  let dangling := {live with levels := Pool.clear}
  unless dangling.visit.isNone && (exec cfg dangling (order 1 .buy 10 1)).answer.isNone do
    throw "dangling level was read"
  let grouped : Policy := {ids := .grouped .bucket}
  let some (maker, _) := (exec cfg (.init grouped cfg) (order 0 .sell 10 1)).answer
    | throw "hint setup"
  let saved := Id.Counters.write maker.fields.saved 0 11
  let stale := {maker with fields := {maker.fields with saved}}
  unless (exec cfg stale (order 1 .buy 10 1)).answer.isNone do
    throw "corrupt maker hint was ignored"
  let some (free, _) := (exec cfg stale (.cancel 0)).answer | throw "public lookup used a hint"
  let some (reused, _) := (exec cfg free (order 2 .sell 10 1)).answer | throw "reuse setup"
  unless reused.fields.saved 0 = 0 &&
      (exec cfg reused (order 1 .buy 10 1)).answer.isSome do
    throw "reused order inherited a stale hint"
  let full := Id.Counters.write {} 3 sentinel
  unless (Id.Counters.walk 4 0 true 4 3 full).isNone &&
      (Id.Counters.walk 4 0 false 4 3 {}).isNone do throw "counter bounds"
  let cs := List.replicate 8 (Command.cancel 0)
  for schedule in [Schedule.block, .staggered, .twoStage, .threeStage] do
    let bad := oneBlock schedule cs (prepare {} cs) [] 1
    unless (dispatch cfg b bad).answer.isNone do throw "missing next lane was read"
    let short := oneBlock schedule cs ((prepare {} cs).take 7) [] 0
    let report := dispatch cfg b short
    unless report.answer.isNone && resultCount report.events = 7 do throw "missing current lane"
  for distance in [4, 8, 16] do
    let cancels := List.replicate (distance + 1) (Command.cancel 0)
    let bad := consumeStages true cancels ((cancels.map hashOf).take distance) 1
    unless (dispatch cfg b bad).answer.isNone do throw "missing staged hint lane"
  unless (Pool.clear.acquire 0).isNone && (Pool.clear.release 0).isNone do throw "pool bounds"

/-- Resolve a false-positive tag, both neighbours, each endpoint and a
one-order queue. A collision may prefetch an order but never its links. -/
def prefetchCases : Test Unit := do
  let cfg := defaultCfg 48
  let p : Policy := {ids := .grouped .bucket}
  let seed := [order 0 .sell 10 2, order 1 .sell 10 2, order 2 .sell 10 2, order 3 .sell 11 2]
  let some b := (runExec cfg (.init p cfg) seed).answer | throw "prefetch setup"
  let links := fun id => resolveHint cfg b (.links id (mixId id))
  unless links 0 == [.order 1, .level 0] && links 1 == [.order 0, .order 2] &&
      links 2 == [.order 1, .level 0] && links 3 == [.level 1] do throw "FIFO prefetch targets"
  let collision := 0x65768ab95889ba95
  unless resolveHint cfg b (.order (mixId collision)) == [.order 0] &&
      (links collision).isEmpty do throw "false-positive ID check"
  let cs := List.replicate 33 (Command.cancel 0)
  for schedule in [Schedule.twoStage, .threeStage] do
    let batch : Batch := {schedule}
    let off := {batch with prefetchSupported := false}
    unless (readyTrace cfg (.init {} cfg) batch cs).isNone &&
        (readyTrace cfg (.init {} cfg) off []).isNone do throw "staged linear index"
    unless plan off cs == direct cs && plan batch (cs.take 31) == plan {} (cs.take 31) do
      throw "staged fallback"
    let some run := readyTrace cfg b batch cs | throw "unsupported grouped policy"
    let links := run.trace.filterMap fun
      | .hint (.links _ _) targets => some targets
      | _ => none
    let expected := if schedule == .threeStage then
        [.order 1, .level 0] :: List.replicate 28 []
      else []
    unless links == expected do throw "retained a stale slot across a cancel"

end PolicyCheck

def main : IO Unit := do
  match PolicyCheck.large *> PolicyCheck.shared *> PolicyCheck.faults *>
      PolicyCheck.prefetchCases *> PolicyCheck.matrix with
  | .error err => throw (IO.userError err)
  | .ok count =>
    unless count = 1600 do throw (IO.userError "incomplete policy matrix")
    IO.println s!"Checked {count} policy restarts, maximum capacities and fault controls"
