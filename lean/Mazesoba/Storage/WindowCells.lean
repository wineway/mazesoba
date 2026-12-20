import Mazesoba.Storage.WindowRefinement

/-! Physical edits for a single step. The shared array stores the pool
ID supplied by the unchanged level map. A side's bitmap has the same
edits restricted to that side. No array or bitmap rebuild is assumed. -/

namespace Mazesoba.Storage.Sliding

def Frame.slot (f : Frame) (k : Nat) := Ring.pos f.width f.head (k - f.start)
def resident (f : Frame) (keys : List Nat) := keys.filter (covered f)
def common (f g : Frame) (keys : List Nat) := keys.filter (fun k => covered f k && covered g k)

variable {f g : Frame} {keys xs ys : List Nat} {i j k : Nat}

theorem slot_key (cut : f.head < f.width) (inside : covered f k) :
    f.start + Ring.rank f.width f.head (f.slot k) = k := by
  simp [covered] at inside
  rw [Frame.slot, Ring.rank_pos cut (by omega)]
  omega

theorem same_slot (cut : f.head < f.width) (goal : Nat)
    (stay : k ∈ common f (step f goal keys) xs) :
    f.slot k = (step f goal keys).slot k := by
  have both := (List.mem_filter.mp stay).2
  simp [covered] at both
  by_cases stop : goal = f.start
  · simp [step, stop]
  by_cases right : f.start < goal
  · simp only [step, if_neg (show ¬(f.width = 0 ∨ goal = f.start) by omega),
      if_pos right, Frame.slot, Frame.shift, if_true] at both ⊢
    exact (Dense.overlap_right cut (by omega) (by omega)).symm
  have safe := (travel_spec cut (show 0 < f.start - goal by omega) false keys).2.1
  simp only [step, if_neg (show ¬(f.width = 0 ∨ goal = f.start) by omega),
    if_neg right, Frame.slot, Frame.shift, Bool.false_eq_true, if_false] at both ⊢
  exact (Dense.overlap_left cut (by omega) (by omega) (by omega)).symm

/-- Each edit consists of at most one key, with a slot disjoint from
every retained slot. The incoming slot may equal the outgoing slot. -/
structure Split (f : Frame) (all edge kept : List Nat) : Prop where
  mem : ∀ k, k ∈ all ↔ k ∈ edge ∨ k ∈ kept
  one : edge.length ≤ 1
  free : ∀ k ∈ edge, f.slot k ∉ kept.map f.slot

theorem split_resident (cut : f.head < f.width) (g : Frame) (xs : List Nat)
    (single : (crossings false f g xs).length ≤ 1) :
    Split f (resident f xs) (crossings false f g xs) (common f g xs) := by
  refine ⟨?_, single, ?_⟩
  · intro k
    cases a : covered f k <;> cases b : covered g k <;>
      simp [resident, crossings, common, a, b]
  · intro k hk hi
    obtain ⟨j, hj, eq⟩ := List.mem_map.mp hi
    simp [crossings] at hk
    simp [common] at hj
    have same : j = k := by rw [← slot_key cut hj.2.1, eq, slot_key cut hk.2.1]
    rw [same] at hj
    simp [hk.2.2] at hj

theorem split_edges (cut : f.head < f.width) (unique : keys.Nodup)
    (side : xs.Sublist keys) (goal : Nat) :
    let g := step f goal keys
    Split f (resident f xs) (crossings false f g xs) (common f g xs) ∧
    Split g (resident g xs) (crossings true f g xs) (common f g xs) := by
  intro g
  have next : g.head < g.width := by
    by_cases eq : goal = f.start
    · simpa [g, step, eq] using cut
    exact (progress cut eq keys).1
  have one (incoming : Bool) : (crossings incoming f g xs).length ≤ 1 :=
    Nat.le_trans (side.filter _).length_le (one_each cut unique goal incoming)
  have enter : crossings true f g xs = crossings false g f xs := by
    unfold crossings
    apply List.filter_congr
    intro k _
    cases covered f k <;> cases covered g k <;> rfl
  have stay : common f g xs = common g f xs := by simp [common, Bool.and_comm]
  refine ⟨split_resident cut g xs (one false), ?_⟩
  rw [enter, stay]
  exact split_resident next f xs (enter ▸ one true)

abbrev Cells := Nat → Option Nat

def Stored (id : Nat → Nat) (f : Frame) (keys : List Nat) (v : Cells) :=
  ∀ i slot, v i = some slot ↔ ∃ k ∈ keys, f.slot k = i ∧ id k = slot

def clearSlot (f : Frame) (leaving : List Nat) (v : Cells) : Cells :=
  match leaving with
  | [] => v
  | k::_ => fun i => if f.slot k = i then none else v i

def writeSlot (id : Nat → Nat) (f : Frame) (entering : List Nat) (v : Cells) : Cells :=
  match entering with
  | [] => v
  | k::_ => fun i => if f.slot k = i then some (id k) else v i

variable {id : Nat → Nat} {v : Cells} {all edge kept : List Nat}

theorem Split.clear (p : Split f all edge kept) (ok : Stored id f all v) :
    Stored id f kept (clearSlot f edge v) := by
  intro i slot
  obtain ⟨mem, one, free⟩ := p
  match edge with
  | [] => simpa [clearSlot, mem] using ok i slot
  | k::rest =>
    have nil : rest = [] := by simpa using one
    subst rest
    by_cases eq : f.slot k = i
    · subst i
      simp only [clearSlot, if_true, reduceCtorEq, false_iff]
      rintro ⟨j, hj, same, _⟩
      exact free k List.mem_cons_self (List.mem_map.mpr ⟨_, hj, same⟩)
    simp [clearSlot, eq, ok i slot, mem]

theorem Split.write (p : Split f all edge kept) (ok : Stored id f kept v) :
    Stored id f all (writeSlot id f edge v) := by
  intro i slot
  obtain ⟨mem, one, free⟩ := p
  match edge with
  | [] => simpa [writeSlot, mem] using ok i slot
  | k::rest =>
    have nil : rest = [] := by simpa using one
    subst rest
    by_cases eq : f.slot k = i
    · subst i
      simp only [writeSlot, if_true, Option.some.injEq]
      constructor
      · exact fun same => ⟨k, (mem k).mpr (.inl List.mem_cons_self), rfl, same⟩
      rintro ⟨j, hj, same, valid⟩
      rcases (mem j).mp hj with here | stays
      · rwa [List.mem_singleton.mp here] at valid
      exact False.elim (free k List.mem_cons_self (List.mem_map.mpr ⟨_, stays, same⟩))
    simp [writeSlot, eq, ok i slot, mem]

theorem edit_cells (cut : f.head < f.width) (unique : keys.Nodup) (goal : Nat)
    (ok : Stored id f (resident f keys) v) :
    let g := step f goal keys
    let after := clearSlot f (crossings false f g keys) v
    Stored id g (resident g keys) (writeSlot id g (crossings true f g keys) after) := by
  obtain ⟨exit, entry⟩ := split_edges cut unique (List.Sublist.refl keys) goal
  apply entry.write
  intro i slot
  rw [exit.clear ok]
  refine exists_congr fun k => and_congr_right fun hk => ?_
  rw [same_slot cut goal hk]


def changeMask (set : Bool) (f : Frame) (edge : List Nat) (a : Bitmap.Image) :=
  match edge with
  | [] => a
  | k::_ => a.change f.width set (f.slot k)

def Mask (f : Frame) (keys : List Nat) (a : Bitmap.Image) :=
  a.Valid (Bitmap.depth f.width) (Bitmap.marked (keys.map f.slot))

theorem Split.support (p : Split f all edge kept) :
    Bitmap.marked (all.map f.slot) = Bitmap.marked ((edge ++ kept).map f.slot) := by
  apply Bitmap.same_support
  intro i
  simp only [List.mem_map, List.mem_append, p.mem]

variable {a : Bitmap.Image}

theorem Split.reset (p : Split f all edge kept) (ok : Mask f all a) :
    Mask f kept (changeMask false f edge a) := by
  unfold Mask at *
  rw [p.support] at ok
  obtain ⟨_, one, free⟩ := p
  match edge with
  | [] => exact ok
  | k::rest =>
    have nil : rest = [] := by simpa using one
    subst rest
    have changed := Bitmap.Image.change_ok ok false (f.slot k)
    have alter := Bitmap.alter_ok false (free k List.mem_cons_self)
    simp only [Bitmap.prior, Bool.false_eq_true, if_false, Bool.not_false, if_true] at alter
    simp only [List.cons_append, List.nil_append, List.map_cons, alter] at changed
    exact changed

theorem Split.set (p : Split f all edge kept) (ok : Mask f kept a) :
    Mask f all (changeMask true f edge a) := by
  unfold Mask at *
  rw [p.support]
  obtain ⟨_, one, free⟩ := p
  match edge with
  | [] => exact ok
  | k::rest =>
    have nil : rest = [] := by simpa using one
    subst rest
    have changed := Bitmap.Image.change_ok ok true (f.slot k)
    have alter := Bitmap.alter_ok true (free k List.mem_cons_self)
    simp only [Bitmap.prior, Bool.false_eq_true, if_false, Bool.not_true, if_true] at alter
    rw [alter] at changed
    exact changed

/-- Reset before set. Each change uses the stored bitmap word propagation
algorithm. Apply this once to the bid sublist and once to the ask sublist. -/
theorem edit_mask (cut : f.head < f.width) (unique : keys.Nodup) (side : xs.Sublist keys)
    (goal : Nat) (ok : Mask f (resident f xs) a) :
    let g := step f goal keys
    let after := changeMask false f (crossings false f g xs) a
    Mask g (resident g xs) (changeMask true g (crossings true f g xs) after) := by
  obtain ⟨exit, entry⟩ := split_edges cut unique side goal
  apply entry.set
  have width : (step f goal keys).width = f.width := by
    by_cases eq : goal = f.start
    · simp [step, eq]
    exact (progress cut eq keys).2.1
  have kept : (common f (step f goal keys) xs).map (step f goal keys).slot =
      (common f (step f goal keys) xs).map f.slot :=
    List.map_congr_left (fun _ hk => (same_slot cut goal hk).symm)
  unfold Mask
  rw [kept, width]
  exact exit.reset ok


/-- The ID array is shared, but only one side's bitmap is walked. -/
def visitCells (f : Frame) (v : Cells) (a : Bitmap.Image) (d : Side) :=
  (Bitmap.around d f.head (a.visit d (Bitmap.depth f.width) 0)).mapM v

private theorem read_slots {rows : Rows} {get : Row → Nat}
    (valid : ∀ x ∈ rows, v (get x) = some x.slot) :
    (rows.map get).mapM v = some (rows.map Row.slot) := by
  induction rows with
  | nil => rfl
  | cons x more ih =>
    rw [List.map_cons, List.mapM_cons, valid _ List.mem_cons_self,
      ih (fun _ h => valid _ (List.mem_cons_of_mem _ h))]
    rfl

theorem visit_cells {p : Locations} {w : Width} {rows : Rows}
    (cut : f.head < f.width) (fit : f.width ≤ sentinel)
    (sorted : Rows.Strict rows) (bound : Rows.Bounded w rows)
    (ok : Aligned f p keys) (side : Rows.keys rows ⊆ keys)
    (levels : ∀ x ∈ rows, id x.key = x.slot)
    (array : Stored id f (resident f keys) v)
    (bits : Mask f (resident f (Rows.keys rows)) a) (d : Side) :
    visitCells f v a d = some ((Rows.visit d (part p .dense rows)).map Row.slot) := by
  let dense := part p .dense rows
  have valid : Dense.OK f.policy w dense :=
    ⟨part_strict sorted .., fun x hx => bound x (List.mem_filter.mp hx).1, part_zone ok side _⟩
  have inside (x : Row) (h : x ∈ rows) : (p x.key).zone = .dense ↔ covered f x.key := by
    rw [ok _ (side (List.mem_map_of_mem h))]
    unfold Frame.route
    split <;> repeat' split
    all_goals simp [covered, Place.zone] <;> omega
  have same : Bitmap.marked ((resident f (Rows.keys rows)).map f.slot) =
      Bitmap.marked (dense.map (Dense.cell f.policy f.head)) := by
    apply Bitmap.same_support
    intro i
    constructor
    · intro hi
      obtain ⟨k,hk,eq⟩ := List.mem_map.mp hi
      obtain ⟨mem, yes⟩ := List.mem_filter.mp hk
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
      exact List.mem_map.mpr ⟨x, List.mem_filter.mpr
        ⟨hx, decide_eq_true ((inside _ hx).mpr yes)⟩, eq⟩
    · intro hi
      obtain ⟨x, hx, eq⟩ := List.mem_map.mp hi
      obtain ⟨mem, yes⟩ := List.mem_filter.mp hx
      exact List.mem_map.mpr ⟨x.key, List.mem_filter.mpr
        ⟨List.mem_map_of_mem mem, (inside _ mem).mp (of_decide_eq_true yes)⟩, eq⟩
  have limits : ∀ i ∈ dense.map (Dense.cell f.policy f.head), i < f.width := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
    exact Ring.pos_lt cut (valid.offset hx).2
  unfold Mask at bits
  rw [same] at bits
  rw [visitCells, Bitmap.Image.visit_ok bits d limits]
  have order := Dense.ring_order valid cut d (Bitmap.visit_sorted d
    (dense.map (Dense.cell f.policy f.head)) (Bitmap.depth f.width) 0) (by
      intro i
      rw [Bitmap.visit_mem]
      exact and_iff_left_of_imp (fun hi => Bitmap.top_group (limits _ hi) fit))
  rw [order]
  apply read_slots
  intro x hx
  obtain ⟨mem, yes⟩ := List.mem_filter.mp (Rows.visit_mem.mp hx)
  exact (array _ _).mpr ⟨x.key, List.mem_filter.mpr
    ⟨side (List.mem_map_of_mem mem), (inside _ mem).mp (of_decide_eq_true yes)⟩,
    rfl, levels _ mem⟩


/-- Read the updated array through the updated side bitmap. This binds
the two physical edits to the row partition used by migration_refines. -/
theorem step_visit {p : Locations} {w : Width} {rows : Rows}
    (cut : f.head < f.width) (fit : f.width ≤ sentinel) (unique : keys.Nodup)
    (sorted : Rows.Strict rows) (bound : Rows.Bounded w rows)
    (ok : Aligned f p keys) (side : (Rows.keys rows).Sublist keys)
    (levels : ∀ x ∈ rows, id x.key = x.slot)
    (array : Stored id f (resident f keys) v)
    (bits : Mask f (resident f (Rows.keys rows)) a) (d : Side) (goal : Nat) :
    let g := step f goal keys
    let after := clearSlot f (crossings false f g keys) v
    let slots := writeSlot id g (crossings true f g keys) after
    let reset := changeMask false f (crossings false f g (Rows.keys rows)) a
    let image := changeMask true g (crossings true f g (Rows.keys rows)) reset
    visitCells g slots image d =
      some ((Rows.visit d (part (relocate f g p) .dense rows)).map Row.slot) := by
  have bounds : (step f goal keys).head < f.width ∧ (step f goal keys).width = f.width := by
    by_cases eq : goal = f.start
    · simpa [step, eq] using cut
    have ⟨small, same, _⟩ := progress cut eq keys
    exact ⟨same ▸ small, same⟩
  exact visit_cells (by rw [bounds.2]; exact bounds.1) (by rw [bounds.2]; exact fit)
    sorted bound (relocate_ok cut ok goal) side.subset levels (edit_cells cut unique goal array)
    (edit_mask cut unique side goal bits) d

end Mazesoba.Storage.Sliding
