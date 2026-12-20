import Mazesoba.Storage.Trim

namespace Mazesoba.Storage

variable {p : Policy} {cfg : Config} {b : Impl p cfg.priceWidth} {s : Book}
  {x : Item} {d : Side} {cell : Id.Cell} {id : Nat}

theorem erased_elsewhere {xs : List Order} (absent : id ∉ xs.map Order.id) :
    eraseId id xs = xs := by
  apply List.filter_eq_self.mpr
  intro y hy
  exact bne_iff_ne.mpr fun he => absent (List.mem_map.mpr ⟨y,hy,he⟩)

theorem erase_head {m : Order} {ms : List Order} (r : WF cfg s)
    (head : s.side d = m :: ms) : s.erase m.id = orient d ms (s.side d.flip) := by
  have unique := (r.sides d).unique
  rw [head, List.cons_append, List.map_cons, List.nodup_cons, List.map_append,
    List.mem_append, not_or] at unique
  have own : eraseId m.id (s.side d) = ms := by
    rw [head, eraseId, List.filter_cons_of_neg (by simp)]
    exact erased_elsewhere unique.1.1
  have other := erased_elsewhere unique.1.2
  cases d <;> simp only [Book.side, Side.flip, Book.erase, orient] at * <;> rw [own, other]

@[simp] theorem erase_side (s : Book) (id : Nat) (d : Side) :
    (s.erase id).side d = eraseId id (s.side d) := by cases d <;> rfl

private theorem no_other (r : Rep cfg b s) (live : x ∈ (b.lane d).items) :
    eraseId x.order.id (s.side d.flip) = s.side d.flip := by
  have mem : x.order ∈ s.side d := by
    rw [← (r.lane d).decoded]; exact List.mem_map_of_mem live
  have unique := (r.wf.sides d).unique
  rw [List.map_append] at unique
  apply erased_elsewhere
  intro wrong
  exact (List.pairwise_append.mp unique).2.2 x.order.id (List.mem_map_of_mem mem)
    x.order.id wrong rfl

private theorem detach (r : Rep cfg b s) (live : x ∈ (b.lane d).items) :
    ((b.lane d).items.erase x).map Item.order = eraseId x.order.id (s.side d) := by
  have unique := r.distinct d
  rw [Impl.items, List.map_append] at unique
  rw [erase_filter (List.pairwise_append.mp unique).1 live, ← (r.lane d).decoded, eraseId,
    List.filter_map]
  rfl

/-- A dangling slot, stale bucket, missing level or failed release is a
model fault. The client never needs to supply the membership proofs. -/
def remove (cfg : Config) (b : Impl p cfg.priceWidth) (d : Side) (x : Item)
    (cell : Id.Cell) : Option (Impl p cfg.priceWidth) :=
  let a := b.lane d
  if cell.data ≠ x.binding ∨ cell ∉ b.ids then none else
  match a.index.fetch x.key with
  | some (some row) =>
    let remaining := a.items.erase x
    match Id.erase p.ids cfg.capacity b.ids cell, Id.Fields.release p.ids cfg.capacity b.fields cell,
        b.orders.release x.slot, trim b d row x.slot with
    | some ids, some fields, some orders, some level =>
      let lane : Lane p cfg.priceWidth :=
    ⟨remaining, level.index, level.top, (b.lane d).links.unlink row.slot x.slot⟩
      let target := level.index.nodes + (b.lane d.flip).index.nodes
      (b.arena.release target).bind fun arena =>
        Impl.checked cfg (Impl.combine d lane (b.lane d.flip) orders level.pool ids fields arena)
    | _, _, _, _ => none
  | _ => none

theorem remove_ok (r : Rep cfg b s) (live : x ∈ (b.lane d).items)
    (mem : cell ∈ b.ids) (link : cell.data = x.binding) :
    ∃ out, remove cfg b d x cell = some out ∧ Rep cfg out (s.erase x.order.id) ∧
      (p.ids ≠ .linear → out.ids ⊆ b.ids) := by
  obtain ⟨row, lev, key, found⟩ := fetch_level r live
  obtain ⟨level, trimEq, trimmed⟩ := trim_ok r live lev key
  have both : x ∈ b.items d := List.mem_append_left _ live
  obtain ⟨os, release, orders⟩ := OrderPool.release_ok (r.orders d) (List.mem_map_of_mem both)
  obtain ⟨ids, erase, idOK, perm, stable⟩ :=
    Id.erase_ok r.ids r.cfgOK.2.2.1 r.cfgOK.2.2.2 mem
  obtain ⟨fields, write, maintained⟩ :=
    Id.Fields.release_ok r.fields r.ids r.cfgOK.2.2.2 mem stable
  let remaining := (b.lane d).items.erase x
  let lane : Lane p cfg.priceWidth :=
    ⟨remaining, level.index, level.top, (b.lane d).links.unlink row.slot x.slot⟩
  have bound : level.index.nodes + (b.lane d.flip).index.nodes ≤ b.nodeCount := by
    rw [node_count b d]
    exact Nat.add_le_add_right (trim_charge r lev _ trimEq) _
  obtain ⟨arena, released, funded, _⟩ := Arena.State.release_ok r.arena bound
  let out := Impl.combine d lane (b.lane d.flip) os level.pool ids fields arena
  have own : View d lane (eraseId x.order.id (s.side d)) := by
    refine ⟨detach r live, trimmed.valid, ?_, trimmed.cache,
      fun y hy => unlink_links r live lev key y (trimmed.subset hy)⟩
    intro k
    rw [← detach r live, prices, List.map_map]
    exact trimmed.covered k
  have rep : Rep cfg out (s.erase x.order.id) := by
    rw [← map_erase (r.orders d).unique both, Impl.items, List.erase_append_left _ live] at orders
    refine assemble r.policy (erase_wf r.wf _) (by rw [erase_side]; exact own)
      (by rw [erase_side, no_other r live]; exact r.lane _) orders trimmed.pool idOK funded maintained ?_
    have eq := (((List.perm_cons_erase mem).symm.map Id.Cell.data).trans (r.table d)).trans
      ((List.perm_cons_erase both).map Item.binding)
    rw [List.map_cons, List.map_cons, link] at eq
    have rest := eq.cons_inv
    rw [Impl.items, List.erase_append_left _ live] at rest
    exact perm.trans rest
  refine ⟨out, ?_, rep, ?_⟩
  · simp only [remove, link, mem, ne_eq, not_true_eq_false, or_self, if_false,
      found, erase, write, release, trimEq, released, Option.some_bind]
    exact rep.checked
  · intro grouped
    have same : out.ids = ids := by unfold out; cases d <;> rfl
    rw [same, stable grouped]
    exact List.erase_subset

def applyCancel (cfg : Config) (b : Impl p cfg.priceWidth) (id hash : Nat) :
    Option (Impl p cfg.priceWidth × Status) :=
  match Id.lookupUsing b.fields.count p cfg.capacity b.ids id hash with
  | none => none
  | some (.miss _) => some (b, .unknown_id)
  | some (.hit c) =>
    match b.readSlot c.slot with
    | none => none
    | some (side, item) => (remove cfg b side item c).map (·, .cancelled)

theorem apply_cancel (r : Rep cfg b s) (id : Nat) :
    ∃ out, applyCancel cfg b id (mixId id) = some (out, (cancel s id).result.code) ∧
      Rep cfg out (cancel s id).book := by
  by_cases present : id ∈ s.ids
  · obtain ⟨cell, mem, key, hit⟩ := r.hit present
    obtain ⟨d, x, hx, link⟩ := r.from_cell mem
    obtain ⟨out, done, valid, _⟩ := remove_ok r hx mem link
    have slot : cell.slot = x.slot := congrArg Binding.slot link
    have eq : id = x.order.id := key.symm.trans (congrArg Binding.id link)
    unfold Id.lookup at hit
    refine ⟨out, ?_, ?_⟩
    · simp [applyCancel, Id.Fields.lookup_ok r.fields r.ids, hit, slot, read_slot r hx, done, cancel, present, silent]
    · rw [cancel, if_pos present, eq]; exact valid
  · obtain ⟨addr, miss, _⟩ := r.fresh present
    unfold Id.lookup at miss
    exact ⟨b, by simp [applyCancel, Id.Fields.lookup_ok r.fields r.ids, miss, cancel, present, silent],
      by simpa [cancel, present, silent] using r⟩

end Mazesoba.Storage
