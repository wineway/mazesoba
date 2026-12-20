import Mazesoba.Storage.BlockBitmap

/-! A block is unopened, entirely empty on the free stack, in the
partial bitmap or full. Released blocks remain below the high-water mark. -/

namespace Mazesoba.Storage.Blocks.Arena

structure OK (s : Nat) (a : Arena) (xs : List Nat) : Prop where
  bound : a.unused ≤ width s
  unique : xs.Nodup
  placed : ∀ x ∈ xs, x < s ∧ x/8 < a.unused
  masks : ∀ i, i < a.unused → Mask s i (a.mask i) xs
  once : a.empty.Nodup
  stack : ∀ i, i ∈ a.empty ↔ i < a.unused ∧ a.mask i = valid s i
  tracks : a.Tracks s

variable {a : Arena} {s x i w top : Nat} {xs ys stack : List Nat} {was : Bool}

theorem clear_ok (s : Nat) : OK s {} [] := by
  refine ⟨Nat.zero_le _, by simp, by simp, fun _ lt => absurd lt (Nat.not_lt_zero _),
    by simp, by simp, ?_⟩
  exact Bitmap.Image.blank _

theorem OK.perm (ok : OK s a xs) (perm : xs.Perm ys) : OK s a ys :=
  ⟨ok.bound, perm.nodup ok.unique, fun x mem => ok.placed x (perm.mem_iff.mpr mem),
    fun i lt => (ok.masks i lt).perm perm, ok.once, ok.stack, ok.tracks⟩

theorem OK.occupied (ok : OK s a xs) (mem : x ∈ xs) :
    a.mask (x/8) ≠ valid s (x/8) := by
  obtain ⟨bound, opened⟩ := ok.placed x mem
  exact fun eq => (ok.masks _ opened).empty.mp eq _ mem bound rfl

theorem OK.live (ok : OK s a xs) :
    x < s ∧ x/8 < a.unused ∧ (a.mask (x/8)).testBit (x%8) = false ↔ x ∈ xs := by
  constructor
  · rintro ⟨bound, opened, absent⟩
    apply Classical.byContradiction
    intro fresh
    have hit := (ok.masks _ opened (x%8)).mpr
      ⟨by omega, by omega, by rwa [Nat.div_add_mod]⟩
    simp [hit] at absent
  · intro mem
    obtain ⟨bound, opened⟩ := ok.placed x mem
    exact ⟨bound, opened, ((ok.masks _ opened).release ok.unique mem bound rfl).1⟩

/-- Insert one live lane. Other masks, including earlier holes on that
price, and the relative order of the remaining empty blocks are untouched. -/
theorem OK.insert (ok : OK s a xs) (inside : i < width s)
    (lo : i ≤ a.unused) (hi : top = max a.unused (i+1))
    (before : i ∈ a.support s ↔ was = true)
    (nodup : stack.Nodup) (rest : ∀ j, j ∈ stack ↔ j ∈ a.empty ∧ j ≠ i)
    (block : x/8 = i) (bound : x < s) (fresh : x ∉ xs)
    (mask : Mask s i w (x :: xs)) (taken : w ≠ valid s i) :
    OK s (a.write s i w top stack was (w != 0)) (x :: xs) := by
  have cap := ok.bound
  refine ⟨show top ≤ width s by omega, List.nodup_cons.mpr ⟨fresh, ok.unique⟩,
    ?_, ?_, nodup, ?_, ok.tracks.write lo hi before (by simp [taken]) stack⟩
  · intro y mem
    change y < s ∧ y/8 < top
    rcases List.mem_cons.mp mem with rfl | old
    · omega
    · have := ok.placed _ old; omega
  · intro j lt
    change j < top at lt
    rw [mask_write]
    split
    next same => rw [same]; exact mask
    next ne => exact (ok.masks _ (by omega)).other_cons (by omega)
  · intro j
    rw [mask_write]
    change j ∈ stack ↔ j < top ∧ _ = valid s j
    rw [rest, ok.stack]
    by_cases hit : j = i
    · simp [hit, taken]
    · rw [and_iff_left hit, if_neg hit]
      have : j < a.unused ↔ j < top := by omega
      rw [this]

/-- Clear the lowest set lane in a partial block. -/
def take (a : Arena) (s i : Nat) : Nat × Arena :=
  let old := a.mask i
  let w := pop old
  (8*i + first old, a.write s i w a.unused a.empty true (w != 0))

theorem take_ok (ok : OK s a xs) (mem : i ∈ a.support s) :
    let r := a.take s i
    OK s r.2 (r.1 :: xs) ∧ r.1 ∉ xs ∧ r.1 < s := by
  obtain ⟨lt, nz, occupied⟩ := mem_support.mp mem
  obtain ⟨block, bound, fresh, mask, taken⟩ := (ok.masks _ lt).take nz
  have busy : i ∉ a.empty := fun h => occupied ((ok.stack i).mp h).2
  exact ⟨ok.insert (Nat.lt_of_lt_of_le lt ok.bound) (by omega) (by omega) (by simp [mem])
    ok.once (fun _ => ⟨fun h => ⟨h, by rintro rfl; contradiction⟩, And.left⟩)
    block bound fresh mask taken, fresh, bound⟩

/-- Lane zero is used when a block is recycled or opened for the first time. -/
def start (a : Arena) (s i top : Nat) (stack : List Nat) : Nat × Arena :=
  let w := cachedValid s i - 1
  (8*i, a.write s i w top stack false (w != 0))

theorem start_ok (ok : OK s a xs) (inside : i < width s)
    (lo : i ≤ a.unused) (hi : top = max a.unused (i+1))
    (available : i = a.unused ∨ i ∈ a.empty)
    (nodup : stack.Nodup) (rest : ∀ j, j ∈ stack ↔ j ∈ a.empty ∧ j ≠ i) :
    let r := a.start s i top stack
    OK s r.2 (r.1 :: xs) ∧ r.1 ∉ xs ∧ r.1 < s := by
  rw [start, cachedValid_eq inside]
  have vacant : Mask s i (valid s i) xs := by
    rcases available with rfl | old
    · intro j
      rw [valid_bit]
      refine ⟨fun p => ⟨p.1, p.2, ?_⟩, fun p => ⟨p.1, p.2.1⟩⟩
      intro mem
      have := ok.placed _ mem
      omega
    · obtain ⟨lt, eq⟩ := (ok.stack _).mp old
      rw [← eq]
      exact ok.masks i lt
  have absent : i ∉ a.support s := by
    rw [mem_support]
    rcases available with rfl | old
    · simp
    · simp [((ok.stack _).mp old).2]
  obtain ⟨bound, fresh, mask, taken⟩ := vacant.open_block inside
  exact ⟨ok.insert inside lo hi (by simp [absent]) nodup rest (show (8*i)/8 = i by omega)
    bound fresh mask taken, fresh, bound⟩

/-- Returning the last lane pushes the block onto the empty stack. A
one-lane final block goes straight from full to empty without a bitmap edit. -/
def release (a : Arena) (s x : Nat) : Arena :=
  let i := x/8
  let old := a.mask i
  let w := old ||| 2^(x%8)
  let vacant := w == cachedValid s i
  a.write s i w a.unused (if vacant then i :: a.empty else a.empty)
    (old != 0) (!vacant)

theorem release_ok (ok : OK s a xs) (mem : x ∈ xs) :
    OK s (a.release s x) (xs.erase x) := by
  let i := x/8
  let w := a.mask i ||| 2^(x%8)
  obtain ⟨bound, opened⟩ := ok.placed x mem
  obtain ⟨_, mask, nz⟩ := (ok.masks _ opened).release ok.unique mem bound rfl
  have taken := ok.occupied mem
  have absent : i ∉ a.empty := fun h => taken ((ok.stack _).mp h).2
  have before : i ∈ a.support s ↔ (a.mask i != 0) = true := by
    simp [mem_support, i, opened, taken]
  have after : w ≠ 0 ∧ w ≠ valid s i ↔ (!(w == valid s i)) = true := by
    simp [w, i, nz]
  unfold release
  dsimp only
  rw [cachedValid_eq (Nat.lt_of_lt_of_le opened ok.bound)]
  refine ⟨ok.bound, ok.unique.erase _, fun y hy => ok.placed y (List.erase_subset hy),
    ?_, ?_, ?_, ok.tracks.write (Nat.le_of_lt opened) (by omega) before after _⟩
  · intro j lt
    rw [mask_write]
    split
    next eq => rw [eq]; exact mask
    next ne => exact (ok.masks j lt).other_erase (Ne.symm ne)
  · change (if w == valid s i then i :: a.empty else a.empty).Nodup
    split
    · exact List.nodup_cons.mpr ⟨absent, ok.once⟩
    · exact ok.once
  · intro j
    rw [mask_write]
    change j ∈ (if w == valid s i then i :: a.empty else a.empty) ↔
      j < a.unused ∧ (if j = i then w else a.mask j) = valid s j
    by_cases hit : j = i
    · subst j
      have lt : i < a.unused := opened
      by_cases e : w = valid s i <;> simp [e, lt, absent]
    · split <;> simp [hit, ok.stack]

end Mazesoba.Storage.Blocks.Arena
