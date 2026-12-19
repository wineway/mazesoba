import Mazesoba.Storage.Probe

/-! Backward-shift deletion. The scan uses the original circular array.
Only the proof cuts the circle just after a previously empty bucket. -/

namespace Mazesoba.Storage.Id.Linear
open Ring

abbrev size (n : Nat) := IdPolicy.linear.groups n
abbrev start (n : Nat) (x : Cell) := IdPolicy.linear.home n x.data.id
abbrev lane (g : Nat) : Addr := ⟨g, 0⟩
abbrev succ (n i : Nat) := (i + 1) % size n

def move (xs : Table) (x : Cell) (hole : Nat) : Table :=
  {x with addr := lane hole} :: xs.erase x

def shift (n : Nat) (xs : Table) (hole scan : Nat) : Nat → Option Table
  | 0 => none
  | fuel + 1 =>
    match xs.find? (fun x => x.addr == lane scan) with
    | none => some xs
    | some x =>
      let home := IdPolicy.linear.savedHome n x.data.id
      if rank (size n) home hole < rank (size n) home scan then
        shift n (move xs x hole) scan (succ n scan) fuel
      else
        shift n xs hole (succ n scan) fuel

def erase (n : Nat) (xs : Table) (x : Cell) :=
  shift n (xs.erase x) x.addr.group (succ n x.addr.group) (size n)

abbrev r (n cut : Nat) := rank (size n) cut

/-- A single hole can interrupt only paths ending in the unexamined suffix.
The final position in this coordinate system was empty before deletion. -/
structure Gap (n cut : Nat) (xs : Table) (hole scan : Nat) : Prop where
  cut_lt : cut < size n
  hole_lt : hole < size n
  scan_lt : scan < size n
  prior : r n cut hole < r n cut scan
  free : lane hole ∉ xs.map Cell.addr
  unique : (xs.map Cell.addr).Nodup
  inside : ∀ x ∈ xs, x.addr.Inside .linear n
  limit : ∀ x ∈ xs, r n cut x.addr.group + 1 < size n
  nowrap : ∀ x ∈ xs, r n cut (start n x) ≤ r n cut x.addr.group
  path : ∀ x ∈ xs, ∀ g, g < size n →
    r n cut (start n x) ≤ r n cut g → r n cut g < r n cut x.addr.group →
    lane g ∈ xs.map Cell.addr ∨ (g = hole ∧ r n cut scan ≤ r n cut x.addr.group)

variable {n cut hole scan k : Nat} {xs : Table} {x : Cell}

private theorem last_empty (hk : k < size n) :
    r n (succ n k) k + 1 = size n := by
  unfold r succ rank
  by_cases last : k + 1 = size n
  · rw [last, Nat.mod_self]
    simp [last]
  · rw [Nat.mod_eq_of_lt (by omega)]
    split <;> omega

private theorem advance (hc : cut < size n) (hk : k < size n)
    (h : r n cut k + 1 < size n) : r n cut (succ n k) = r n cut k + 1 := by
  rcases Ring.step hc hk with he | he
  · exact he
  · have he' : succ n k = cut := he
    rw [← he', last_empty hk] at h
    exact False.elim ((Nat.lt_irrefl _) h)

private theorem succ_lt (n k : Nat) : succ n k < size n :=
  Nat.mod_lt _ (IdPolicy.positive ..)

private theorem path_iff (hc : cut < size n) (hx : x.addr.group < size n) (hk : k < size n)
    (no : r n cut (start n x) ≤ r n cut x.addr.group) :
    onPath .linear n x k ↔
      r n cut (start n x) ≤ r n cut k ∧ r n cut k < r n cut x.addr.group := by
  have hs : start n x < size n := IdPolicy.home_lt ..
  have stop : r n cut x.addr.group < size n := rank_lt hc hx
  change rank (size n) (start n x) k < rank (size n) (start n x) x.addr.group ↔ _
  rw [← rotate hc hs hk, ← rotate hc hs hx]
  change rank (size n) (r n cut (start n x)) (r n cut k) <
    rank (size n) (r n cut (start n x)) (r n cut x.addr.group) ↔ _
  have linear {a b t z : Nat} (hle : a ≤ b) (bound : b < z) :
      rank z a t < rank z a b ↔ a ≤ t ∧ t < b := by
    simp only [rank, if_pos hle]
    split <;> omega
  exact linear no stop

private theorem begin_gap (h : Sane .linear n xs) (hx : x ∈ xs) (hk : k < size n)
    (empty : lane k ∉ xs.map Cell.addr) :
    Gap n (succ n k) (xs.erase x) x.addr.group (succ n x.addr.group) := by
  let c := succ n k
  have hc : c < size n := succ_lt ..
  have last : r n c k + 1 = size n := last_empty hk
  have lim : ∀ y ∈ xs, r n c y.addr.group + 1 < size n := by
    intro y hy
    have lt : r n c y.addr.group < size n := rank_lt hc (h.inside y hy).1
    have diff : r n c y.addr.group ≠ r n c k := by
      intro eq
      have same := (rank_inj hc (h.inside y hy).1 hk).mp eq
      have addr : y.addr = lane k := by rw [← same, lane, ← linear_lane h hy]
      exact empty (addr ▸ List.mem_map_of_mem hy)
    omega
  have no : ∀ y ∈ xs, r n c (start n y) ≤ r n c y.addr.group := by
    intro y hy
    apply Nat.le_of_not_gt
    intro gt
    apply empty
    apply h.reach y hy rfl k hk
    have hs : start n y < size n := IdPolicy.home_lt ..
    have small : r n c (start n y) < size n := rank_lt hc hs
    change rank (size n) (start n y) k < rank (size n) (start n y) y.addr.group
    rw [← rotate hc hs hk, ← rotate hc hs (h.inside y hy).1]
    change rank (size n) (r n c (start n y)) (r n c k) <
      rank (size n) (r n c (start n y)) (r n c y.addr.group)
    unfold rank
    split <;> split <;> omega
  have step' := advance hc (h.inside x hx).1 (lim x hx)
  refine ⟨hc, (h.inside x hx).1, succ_lt .., ?_, ?_, ?_, fun y hy => h.inside y
    (List.erase_subset hy), fun y hy => lim y (List.erase_subset hy),
    fun y hy => no y (List.erase_subset hy), ?_⟩
  · exact step'.symm ▸ Nat.lt_succ_self _
  · rw [map_erase h.unique hx]
    have old : lane x.addr.group = x.addr := by rw [lane, ← linear_lane h hx]
    rw [old]
    exact h.unique.not_mem_erase
  · rw [map_erase h.unique hx]
    exact h.unique.erase _
  · intro y hy j hj lo hi
    have orig := List.erase_subset hy
    have pass := (path_iff hc (h.inside y orig).1 hj (no y orig)).mpr ⟨lo, hi⟩
    have occ : lane j ∈ xs.map Cell.addr := h.reach y orig rfl j hj pass
    by_cases he : lane j = x.addr
    · have eq : j = x.addr.group := congrArg Addr.group he
      right
      refine ⟨eq, ?_⟩
      change r n c (succ n x.addr.group) ≤ _
      rw [step', ← eq]
      exact hi
    · left
      rw [map_erase h.unique hx]
      exact h.unique.mem_erase_iff.mpr ⟨he, occ⟩

private theorem Gap.scan_step (h : Gap n cut xs hole scan) (hx : x ∈ xs)
    (eq : x.addr = lane scan) :
    r n cut (succ n scan) = r n cut scan + 1 := by
  apply advance h.cut_lt h.scan_lt
  have lim := h.limit x hx
  rw [eq] at lim
  exact lim

private theorem Gap.skip (h : Gap n cut xs hole scan) (hx : x ∈ xs) (eq : x.addr = lane scan)
    (keep : ¬onPath .linear n x hole) : Gap n cut xs hole (succ n scan) := by
  have inc := h.scan_step hx eq
  refine { h with
    scan_lt := succ_lt ..
    prior := by rw [inc]; exact Nat.lt_succ_of_lt h.prior
    path := ?_ }
  intro y hy g hg lo hi
  rcases h.path y hy g hg lo hi with occ | ⟨rfl, le⟩
  · exact .inl occ
  right
  refine ⟨rfl, ?_⟩
  rw [inc]
  apply Nat.lt_of_le_of_ne le
  intro he
  have same := (rank_inj h.cut_lt h.scan_lt (h.inside y hy).1).mp he
  have laneEq : y.addr.lane = 0 := Nat.eq_zero_of_le_zero
    (Nat.le_of_lt_succ (h.inside y hy).2)
  have ay : x.addr = y.addr := by rw [eq, same, lane, ← laneEq]
  have xy := same_key h.unique hx hy ay
  subst y
  exact keep ((path_iff h.cut_lt (h.inside x hx).1 hg (h.nowrap x hx)).mpr ⟨lo, hi⟩)

private theorem Gap.slide (h : Gap n cut xs hole scan) (hx : x ∈ xs)
    (eq : x.addr = lane scan) (cross : onPath .linear n x hole) :
    Gap n cut (move xs x hole) scan (succ n scan) := by
  have inc := h.scan_step hx eq
  have ⟨hxlo, hxhi⟩ :=
    (path_iff h.cut_lt (h.inside x hx).1 h.hole_lt (h.nowrap x hx)).mp cross
  have deleted : (xs.erase x).map Cell.addr = (xs.map Cell.addr).erase (lane scan) := by
    rw [map_erase h.unique hx, eq]
  have prior := h.prior
  have diff : hole ≠ scan := fun he => (Nat.ne_of_lt prior) (congrArg (r n cut) he)
  have kept : ∀ g, g ≠ scan → lane g ∈ xs.map Cell.addr → lane g ∈ (move xs x hole).map Cell.addr := by
    intro g ne old
    apply List.mem_cons_of_mem
    rw [deleted]
    exact h.unique.mem_erase_iff.mpr ⟨fun he => ne (congrArg Addr.group he), old⟩
  refine ⟨h.cut_lt, h.scan_lt, succ_lt .., by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [move, List.map_cons, deleted]
    intro mem
    exact (List.mem_cons.mp mem).elim (fun he => diff (congrArg Addr.group he.symm))
      h.unique.not_mem_erase
  · rw [move, List.map_cons, deleted]
    exact List.nodup_cons.mpr ⟨fun mem => h.free (List.erase_subset mem), h.unique.erase _⟩
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | rest
    · exact ⟨h.hole_lt, Nat.zero_lt_one⟩
    exact h.inside y (List.erase_subset rest)
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | rest
    · have lim := h.limit x hx
      change r n cut hole + 1 < size n
      omega
    exact h.limit y (List.erase_subset rest)
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | rest
    · exact hxlo
    exact h.nowrap y (List.erase_subset rest)
  · intro y hy g hg lo hi
    by_cases next : g = scan
    · subst g
      exact .inr ⟨rfl, by omega⟩
    left
    by_cases was : g = hole
    · subst g
      exact List.mem_cons_self
    apply kept g next
    rcases List.mem_cons.mp hy with rfl | rest
    · exact (h.path x hx g hg lo (Nat.lt_trans hi hxhi)).resolve_right (fun e => was e.1)
    exact (h.path y (List.erase_subset rest) g hg lo hi).resolve_right (fun e => was e.1)

private theorem Gap.finish (h : Gap n cut xs hole scan) (empty : lane scan ∉ xs.map Cell.addr) :
    Sane .linear n xs := by
  refine ⟨h.inside, h.unique, ?_⟩
  intro y hy _ g hg path
  have ⟨lo, hi⟩ := (path_iff h.cut_lt (h.inside y hy).1 hg (h.nowrap y hy)).mp path
  rcases h.path y hy g hg lo hi with mem | ⟨rfl, later⟩
  · exact mem
  exfalso
  apply empty
  rcases Nat.eq_or_lt_of_le later with eq | lt
  · have same := (rank_inj h.cut_lt h.scan_lt (h.inside y hy).1).mp eq
    have laneEq : y.addr.lane = 0 := Nat.eq_zero_of_le_zero
      (Nat.le_of_lt_succ (h.inside y hy).2)
    rw [same, lane, ← laneEq]
    exact List.mem_map_of_mem hy
  · have ne := Nat.ne_of_lt h.prior
    exact (h.path y hy scan h.scan_lt (Nat.le_trans lo (Nat.le_of_lt h.prior)) lt).resolve_right
      (fun e => ne (congrArg (r n cut) e.1.symm))

theorem shift_ok (fuel : Nat) (h : Gap n cut xs hole scan)
    (enough : size n ≤ r n cut scan + fuel) :
    ∃ ys, shift n xs hole scan fuel = some ys ∧ Sane .linear n ys ∧
      (ys.map Cell.data).Perm (xs.map Cell.data) := by
  induction fuel generalizing xs hole scan with
  | zero =>
    have lt : r n cut scan < size n := rank_lt h.cut_lt h.scan_lt
    omega
  | succ fuel ih =>
    rw [shift]
    cases lookup : xs.find? (fun x => x.addr == lane scan) with
    | none =>
      refine ⟨xs, rfl, h.finish ?_, .refl _⟩
      intro occ
      obtain ⟨y, hy, eq⟩ := List.mem_map.mp occ
      exact List.find?_eq_none.mp lookup y hy (by simp [eq])
    | some x =>
      have hx := List.mem_of_find?_eq_some lookup
      have hit := List.find?_some lookup
      have eq : x.addr = lane scan := eq_of_beq hit
      have inc := h.scan_step hx eq
      have room : size n ≤ r n cut (succ n scan) + fuel := by omega
      simp only [IdPolicy.saved_home]
      split
      next swap =>
        have path : onPath .linear n x hole := by rw [onPath, eq]; exact swap
        obtain ⟨ys, endEq, sane, perm⟩ := ih (h.slide hx eq path) room
        refine ⟨ys, endEq, sane, perm.trans ?_⟩
        exact (List.perm_cons_erase hx).symm.map Cell.data
      next keep =>
        exact ih (h.skip hx eq (by rw [onPath, eq]; exact keep)) room

theorem erase_ok (h : Sane .linear n xs) (hn : 0 < n) (hi : n < 2^32)
    (le : xs.length ≤ n) (hx : x ∈ xs) :
    ∃ ys, erase n xs x = some ys ∧ Sane .linear n ys ∧
      (ys.map Cell.data).Perm ((xs.erase x).map Cell.data) := by
  obtain ⟨⟨k,l⟩, ⟨hk,hl⟩, free⟩ := has_empty .linear hn hi le
  have zero : l = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hl)
  subst l
  exact shift_ok _ (begin_gap h hx hk free) (Nat.le_add_left ..)

end Mazesoba.Storage.Id.Linear
