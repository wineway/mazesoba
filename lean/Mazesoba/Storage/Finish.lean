import Mazesoba.Storage.Loop

namespace Mazesoba.Storage

variable {p : Policy} {cfg : Config} {s : Book} {b mid : Impl p cfg.priceWidth}
  {d : Side} {t : Order} {saved : Id.Addr} {q : Nat}

/-- The linear table can move a cell into the saved hole during a fill.
A nonempty residual then needs a fresh probe. -/
def residualAddr (cfg : Config) (b : Impl p cfg.priceWidth) (t : Order) (q : Nat)
    (saved : Id.Addr) : Option Id.Addr :=
  if q ≠ t.qty.val ∧ p.ids = .linear then
    match Id.lookup p.ids cfg.capacity b.ids t.id with
    | some (.miss a) => some a
    | _ => none
  else some saved

theorem residual_addr (r : Rep cfg mid s) (fresh : t.id ∉ s.ids)
    (v : Id.Vacancy p.ids cfg.capacity b.ids t.id saved) (stable : retained b mid)
    (unmoved : q = t.qty.val → mid = b) :
    ∃ a, residualAddr cfg mid t q saved = some a ∧
      Id.Vacancy p.ids cfg.capacity mid.ids t.id a := by
  rw [residualAddr]
  split
  · obtain ⟨a, miss, valid⟩ := r.fresh fresh
    exact ⟨a, by simp [miss], valid⟩
  next h =>
    refine ⟨saved, rfl, ?_⟩
    by_cases eq : q = t.qty.val
    · rwa [unmoved eq]
    have group : p.ids ≠ .linear := fun linear => h ⟨eq, linear⟩
    have sub := stable group
    cases type : p.ids with
    | linear => contradiction
    | grouped m =>
      rw [type] at v
      exact Id.saved_vacancy v sub

def accept (t : Order) (q : Nat) : Result := ⟨.accepted, ⟨t.qty.val - q⟩, ⟨q⟩⟩
def status (c : Status) : Result := ⟨c, ⟨0⟩, ⟨0⟩⟩

def finish (cfg : Config) (mid : Impl p cfg.priceWidth) (d : Side) (t : Order) (q : Nat)
    (saved : Id.Addr) : Option (Impl p cfg.priceWidth × Result) :=
  if q = 0 then some (mid, accept t 0)
  else if q = t.qty.val ∧ mid.orders.size = cfg.capacity then some (mid, status .capacity_exceeded)
  else do
    let a ← residualAddr cfg mid t q saved
    let out ← rest cfg mid d {t with qty := ⟨q⟩} a
    return (out, accept t q)

theorem same_amount (h : WF cfg s) (d : Side) (t : Order) :
    let w := sweep d t t.qty.val (s.side d.flip)
    w.remaining = t.qty.val ↔ w.trades = [] := by
  have balance := (sweep_balance d t t.qty.val (s.side d.flip)).taker
  have pos := fill_limits d t t.qty.val (s.side d.flip)
    (fun m hm => ((h.sides d).oppValid m hm).2.2)
  dsimp only
  cases eq : (sweep d t t.qty.val (s.side d.flip)).trades with
  | nil =>
    rw [eq, filled_nil] at balance
    simp [show (sweep d t t.qty.val (s.side d.flip)).remaining = t.qty.val by omega]
  | cons a as' =>
    have positive := (pos a (by rw [eq]; simp)).2.1
    rw [eq, filled_cons] at balance
    simp only [List.cons_ne_nil, iff_false]
    omega

theorem residual_fresh (fresh : t.id ∉ s.ids) (d : Side) :
    t.id ∉ (orient d (s.side d) (sweep d t t.qty.val (s.side d.flip)).makers).ids := by
  intro live
  have mem := (ids_sides _ d _).mpr live
  rw [own_side, opp_side, List.map_append] at mem
  apply fresh
  apply (ids_sides s d _).mp
  rw [List.map_append]
  exact ((sweep_remainder d t t.qty.val (s.side d.flip)).ids.append_left _).subset mem

theorem finish_ok (r : Rep cfg b s) (valid : t.Valid cfg) (fresh : t.id ∉ s.ids)
    (v : Id.Vacancy p.ids cfg.capacity b.ids t.id saved)
    (post : Rep cfg mid (orient d (s.side d) (sweep d t t.qty.val (s.side d.flip)).makers))
    (stable : retained b mid)
    (same : (sweep d t t.qty.val (s.side d.flip)).trades = [] → mid = b) :
    let w := sweep d t t.qty.val (s.side d.flip)
    let expected := Mazesoba.execute cfg s d t
    ∃ out, finish cfg mid d t w.remaining saved = some (out, expected.result) ∧
      w.trades = expected.trades ∧ Rep cfg out expected.book := by
  let w := sweep d t t.qty.val (s.side d.flip)
  let now := orient d (s.side d) w.makers
  have cap : now.size ≤ cfg.capacity := post.wf.capacity
  have size : mid.orders.size = now.size := post.size
  have iff : w.remaining = t.qty.val ↔ w.trades = [] := same_amount r.wf d t
  have unmoved : w.remaining = t.qty.val → mid = b := fun eq => same (iff.mp eq)
  have height : w.remaining ≤ t.qty.val :=
    Nat.le.intro (sweep_balance d t t.qty.val (s.side d.flip)).taker.symm
  dsimp only [Mazesoba.execute]
  rw [show sweep d t t.qty.val (s.side d.flip) = w from rfl]
  by_cases zero : w.remaining = 0
  · have ok : ¬ cfg.capacity < (proposal d t (s.side d) w).size := by
      simp only [proposal, zero, if_true]
      exact Nat.not_lt_of_ge cap
    rw [if_neg ok]
    exact ⟨mid, by simp only [finish, zero, if_true, accept], rfl,
      by simp only [proposal, zero, if_true]; exact post⟩
  have plus : (proposal d t (s.side d) w).size = now.size + 1 := by
    simp only [proposal, now, if_neg zero, size_orient, length_enqueue]; omega
  by_cases full : cfg.capacity < (proposal d t (s.side d) w).size
  · have no : w.trades = [] := Classical.byContradiction
      (fun trades => Nat.not_lt_of_ge (room_after_fill r.wf d t trades) full)
    have eq := iff.mpr no
    rw [if_pos full]
    exact ⟨mid, by rw [finish, if_neg zero, if_pos ⟨eq, by omega⟩]; rfl,
      no, by rw [same no]; exact r⟩
  have room : now.size < cfg.capacity := by omega
  have smaller : mid.orders.size ≠ cfg.capacity := by omega
  have absent := residual_fresh fresh d
  have left : ({t with qty := ⟨w.remaining⟩} : Order).Valid cfg :=
    ⟨⟨valid.1.1, valid.1.2.1, Nat.lt_of_le_of_lt height valid.1.2.2⟩, valid.2.1, Nat.pos_of_ne_zero zero⟩
  obtain ⟨a, addr, free⟩ := residual_addr post absent v stable unmoved
  have clear : ∀ y ∈ now.side d.flip, before d t.price y.price = false := by
    rw [show now.side d.flip = w.makers from opp_side ..]
    exact sweep_maximal d t _ _ (r.wf.sides d).oppSorted (Nat.pos_of_ne_zero zero)
  obtain ⟨out, rested, rep⟩ := rest_ok (o := {t with qty := ⟨w.remaining⟩})
    post clear left absent room free
  rw [if_neg full]
  refine ⟨out, ?_, rfl, ?_⟩
  · rw [finish, if_neg zero, if_neg (fun h => smaller h.2), addr]
    simp [rested, accept]
  · rw [own_side, opp_side] at rep
    simp only [proposal, if_neg zero]
    exact rep

end Mazesoba.Storage
