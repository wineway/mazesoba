import Mazesoba.Storage.Window
import Mazesoba.Storage.Observe

/-! Decode the *edited* locations into sparse rows and a circular bitmap.
Queue links, level IDs, order slots, and the cached best rows belong to the
unchanged book. The location map specifies the price index at row granularity. -/

namespace Mazesoba.Storage.Sliding

def Frame.policy (f : Frame) : Policy := {start := f.start, width := f.width}

def Place.zone : Place → Zone
  | .low => .low
  | .cell _ => .dense
  | .high => .high

def Place.slot : Place → Nat
  | .cell i => i
  | _ => sentinel

def part (a : Locations) (z : Zone) (xs : Rows) :=
  xs.filter fun x => decide ((a x.key).zone = z)

def read (f : Frame) (a : Locations) (xs : Rows) (d : Side) : Option Rows := do
  let cells := part a .dense xs
  let marks := Bitmap.marked (cells.map fun x => (a x.key).slot)
  let mid ← Dense.decodeRing f.policy f.head d cells (Bitmap.visit d marks (Bitmap.depth f.width) 0)
  let low := Rows.visit d (part a .low xs)
  let high := Rows.visit d (part a .high xs)
  return if d = .buy then high ++ mid ++ low else low ++ mid ++ high

variable {f : Frame} {a : Locations} {keys : List Nat} {w : Width}
  {x y : Row} {xs : Rows} {k t : Nat}

theorem part_strict (sorted : Rows.Strict xs) (a : Locations) (z : Zone) :
    Rows.Strict (part a z xs) :=
  List.pairwise_map.mpr ((List.pairwise_map.mp sorted).sublist List.filter_sublist)

theorem part_zone (ok : Aligned f a keys) (all : Rows.keys xs ⊆ keys) (z : Zone) :
    Within f.policy z (part a z xs) := by
  intro x mem
  obtain ⟨live, place⟩ := List.mem_filter.mp mem
  rw [ok _ (all (List.mem_map_of_mem live))] at place
  rw [← of_decide_eq_true place]
  simp only [Frame.policy, Policy.zone, Frame.route, Bool.not_true, Bool.false_eq_true, if_false]
  split <;> repeat' split
  all_goals first | rfl | omega

theorem parts (ok : Aligned f a keys) (all : Rows.keys xs ⊆ keys) (sorted : Rows.Strict xs) :
    part a .low xs ++ part a .dense xs ++ part a .high xs = xs := by
  have lo := part_zone ok all .low
  have mid := part_zone ok all .dense
  have hi := part_zone ok all .high
  have left := Rows.Strict.append (part_strict sorted a .low) (part_strict sorted a .dense)
    (fun x hx y hy => low_first (lo x hx) (by rw [mid y hy]; decide))
  have strict := Rows.Strict.append left (part_strict sorted a .high) (by
    intro x hx y hy
    rcases List.mem_append.mp hx with below | inside
    · exact low_first (lo x below) (by rw [hi y hy]; decide)
    exact high_last (mid x inside) (hi y hy))
  apply ordered_ext (r := fun x y : Row => x.key < y.key)
    (fun _ _ lt gt => Nat.lt_asymm lt gt) (List.pairwise_map.mp strict)
    (List.pairwise_map.mp sorted)
  intro x
  cases zone : (a x.key).zone <;> simp [part, zone]

theorem dense_location (ok : Aligned f a keys) (all : Rows.keys xs ⊆ keys)
    (live : x ∈ part a .dense xs) :
    a x.key = .cell (Dense.cell f.policy f.head x) := by
  have zone := (dense_iff.mp (part_zone ok all .dense x live)).2
  change f.start ≤ x.key ∧ x.key - f.start < f.width at zone
  rw [ok _ (all (List.mem_map_of_mem (List.mem_filter.mp live).1))]
  rw [Frame.route, if_neg (by omega), if_pos (by omega)]
  rfl

theorem read_ok (ok : Aligned f a keys) (all : Rows.keys xs ⊆ keys)
    (cut : f.head < f.width) (fit : f.width ≤ sentinel)
    (sorted : Rows.Strict xs) (bound : Rows.Bounded w xs) (d : Side) :
    read f a xs d = some (Rows.visit d xs) := by
  have valid : Dense.OK f.policy w (part a .dense xs) :=
    ⟨part_strict sorted .., fun x hx => bound x (List.mem_filter.mp hx).1, part_zone ok all _⟩
  have slots : ((part a .dense xs).map fun x => (a x.key).slot) =
      (part a .dense xs).map (Dense.cell f.policy f.head) := by
    apply List.map_congr_left
    intro x hx
    rw [dense_location ok all hx]
    rfl
  have visit := Dense.ring_visit valid cut fit d
  unfold Dense.ringVisit at visit
  change Dense.decodeRing f.policy f.head d (part a .dense xs) (Bitmap.visit d
    (Bitmap.marked ((part a .dense xs).map (Dense.cell f.policy f.head)))
    (Bitmap.depth f.width) 0) = _ at visit
  rw [read]
  dsimp only
  rw [slots, visit]
  conv => rhs; rw [← parts ok all sorted]
  cases d <;> simp [Rows.visit]

theorem migration_preserves_rows (ok : Aligned f a keys) (all : Rows.keys xs ⊆ keys)
    (cut : f.head < f.width) (fit : f.width ≤ sentinel)
    (sorted : Rows.Strict xs) (bound : Rows.Bounded w xs) (d : Side) (goal : Nat) :
    let next := step f goal keys
    read next (relocate f next a) xs d = read f a xs d := by
  intro next
  rw [read_ok ok all cut fit sorted bound]
  have nextCut : next.head < next.width ∧ next.width = f.width := by
    by_cases same : goal = f.start
    · simpa [next, step, same] using cut
    have ⟨first, eq, _⟩ := progress cut same keys
    exact ⟨first, eq⟩
  exact read_ok (relocate_ok cut ok goal) all nextCut.1 (nextCut.2.symm ▸ fit) sorted bound d


variable {p : Policy} {cfg : Config} {s : Book} {b : Impl p cfg.priceWidth}

def liveKeys (book : Impl p w) := Rows.keys (book.rows .buy)

theorem all_live (book : Impl p w) (d : Side) :
    Rows.keys (book.lane d).index.rows ⊆ liveKeys book := by
  cases d <;> intro i hi <;> simp only [liveKeys, Impl.rows, Rows.keys, Side.flip, List.map_append, List.mem_append] <;>
    first | left; exact hi | right; exact hi

theorem joint_sorted (r : Rep cfg b s) : Rows.Strict (b.rows .buy) := by
  refine Rows.Strict.append (r.lane .buy).index.sorted (r.lane .sell).index.sorted ?_
  intro x hx y hy
  obtain ⟨i, hi, ki⟩ := List.mem_map.mp (((r.lane .buy).covered _).mp
    (List.mem_map_of_mem (f := Row.key) hx))
  obtain ⟨j, hj, kj⟩ := List.mem_map.mp (((r.lane .sell).covered _).mp
    (List.mem_map_of_mem (f := Row.key) hy))
  have sep := (r.wf.sides .buy).spread i hi j hj
  simp only [before, decide_eq_false_iff_not] at sep
  omega

theorem unique_keys (r : Rep cfg b s) : (liveKeys b).Nodup := (joint_sorted r).nodup

/-- Look at the first nonempty side. Rightward motion needs the lowest
key (bids first). Leftward motion needs the highest (asks first). -/
def nearest (b : Impl p w) (a : Locations) (z : Zone) (right : Bool) :=
  if right then
    (Rows.top .sell (part a z b.bid.index.rows)).or (Rows.top .sell (part a z b.ask.index.rows))
  else
    (Rows.top .buy (part a z b.ask.index.rows)).or (Rows.top .buy (part a z b.bid.index.rows))

theorem nearest_eq (b : Impl p w) (a : Locations) (z : Zone) (right : Bool) :
    nearest b a z right = Rows.top (if right then .sell else .buy) (part a z (b.rows .buy)) := by
  cases right <;> simp [nearest, Impl.rows, Impl.lane, Side.flip, part, Rows.top_append]

def extrema (b : Impl p w) (a : Locations) (right : Bool) :=
  Rows.keys ((nearest b a .dense right).toList ++
    (nearest b a (if right then .high else .low) right).toList)

theorem extrema_cover (r : Rep cfg b s) (ok : Aligned f a (liveKeys b)) (right : Bool) :
    covers f right (extrema b a right) (liveKeys b) := by
  have sub (z : Zone) (row : Row) (h : row ∈ (nearest b a z right).toList) :
      row ∈ part a z (b.rows .buy) := by
    rw [nearest_eq] at h
    exact Rows.top_mem (Option.mem_toList.mp h)
  constructor
  · intro k hk
    obtain ⟨row, here, rfl⟩ := List.mem_map.mp hk
    rcases List.mem_append.mp here with h | h
    all_goals exact List.mem_map_of_mem (List.mem_filter.mp (sub _ _ h)).1
  intro k hk relevant
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
  let z := (a x.key).zone
  have inside : x ∈ part a z (b.rows .buy) :=
    List.mem_filter.mpr ⟨hx, decide_eq_true rfl⟩
  have typed (row : Row) (h : row ∈ part a z (b.rows .buy)) : f.policy.zone row.key = z :=
    part_zone ok (fun _ h => h) z row h
  have zx := typed x inside
  have band : z = .dense ∨ z = (if right then .high else .low) := by
    simp only [Frame.policy, Policy.zone, Bool.not_true, Bool.false_eq_true, if_false] at zx
    cases right <;> simp at relevant ⊢ <;> split at zx <;> repeat' split at zx
    all_goals first | omega | simp_all
  cases hit : nearest b a z right with
  | none =>
    rw [nearest_eq, Rows.top_eq_nil] at hit
    rw [hit] at inside
    contradiction
  | some y =>
    have here : y ∈ (nearest b a z right).toList := by simp [hit]
    have zy := typed y (sub _ _ here)
    have mem : y.key ∈ extrema b a right := by
      apply List.mem_map_of_mem (f := Row.key)
      apply List.mem_append.mpr
      rcases band with eq | eq
      · exact .inl (eq ▸ here)
      · exact .inr (eq ▸ here)
    rw [nearest_eq] at hit
    have best := Rows.top_best (part_strict (joint_sorted r) a z) hit x inside
    have same : (f.start ≤ x.key ↔ f.start ≤ y.key) ∧
        (x.key < f.start + f.width ↔ y.key < f.start + f.width) := by
      have equal := zx.trans zy.symm
      simp only [Frame.policy, Policy.zone, Bool.not_true, Bool.false_eq_true, if_false] at equal
      split at equal <;> repeat' split at equal
      all_goals first | contradiction | omega
    refine ⟨y.key, mem, same.1, same.2, ?_⟩
    · cases right <;> simpa [ahead] using best

theorem nearest_travel {limit : Nat} (r : Rep cfg b s) (ok : Aligned f a (liveKeys b))
    (cut : f.head < f.width) (moving : 0 < limit) (right : Bool) :
    travel f right limit (extrema b a right) = travel f right limit (liveKeys b) :=
  endpoints cut moving (extrema_cover r ok right)

theorem cell_exclusive (r : Rep cfg b s) (ok : Aligned f a (liveKeys b))
    (cut : f.head < f.width) (fit : f.width ≤ sentinel)
    (bid : x ∈ part a .dense b.bid.index.rows) (ask : y ∈ part a .dense b.ask.index.rows) :
    (a x.key).slot ≠ (a y.key).slot := by
  have left := part_zone ok (all_live b .buy) .dense x bid
  have right := part_zone ok (all_live b .sell) .dense y ask
  rw [dense_location ok (all_live b .buy) bid, dense_location ok (all_live b .sell) ask]
  have hx := (Dense.cell_safe (p := f.policy) fit cut left).2.2
  have hy := (Dense.cell_safe (p := f.policy) fit cut right).2.2
  intro eq
  change Dense.cell f.policy f.head x = Dense.cell f.policy f.head y at eq
  exact r.disjoint (d := .buy) (List.mem_filter.mp bid).1 (List.mem_filter.mp ask).1
    (by rw [← hx, eq, hy])

def visitSide (book : Impl p w) (f : Frame) (a : Locations) (d : Side) : Option (List Order) := do
  let levels ← read f a (book.lane d).index.rows d
  let runs ← levels.mapM (book.readQueue d)
  return runs.flatten.map Item.order

/-- Follow the original level IDs and the existing stored FIFO walks.
Both side caches and every entry of a logical snapshot are preserved. -/
theorem migration_refines (r : Rep cfg b s) (ok : Aligned f a (liveKeys b))
    (cut : f.head < f.width) (fit : f.width ≤ sentinel) (goal : Nat) (d : Side) :
    let next := step f goal (liveKeys b)
    let out := relocate f next a
    (read next out (b.lane d).index.rows d).bind List.head? = (b.lane d).cache ∧
      visitSide b next out d = some (s.side d) ∧
      (crossings true f next (liveKeys b)).length ≤ 1 ∧
      (crossings false f next (liveKeys b)).length ≤ 1 := by
  intro next out
  have v := r.lane d
  have same : read next out (b.lane d).index.rows d =
      some (Rows.visit d (b.lane d).index.rows) :=
    (migration_preserves_rows ok (all_live b d) cut fit v.index.sorted v.index.bound d goal).trans
      (read_ok ok (all_live b d) cut fit v.index.sorted v.index.bound d)
  refine ⟨?_, ?_, one_each cut (unique_keys r) goal true, one_each cut (unique_keys r) goal false⟩
  · rw [same, v.cache, Rows.top_visit]; rfl
  · have source := visit_side r d
    rw [Impl.visitSide, Index.visit_ok v.index r.fit] at source
    rw [visitSide, same]
    exact source

end Mazesoba.Storage.Sliding
