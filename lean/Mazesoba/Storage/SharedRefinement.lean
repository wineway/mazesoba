import Mazesoba.Storage.History

/-! Refinement from shared blocks to the logical book. The order
IDs, queues and public observations agree without identifying addresses. -/

namespace Mazesoba.Storage

variable {p : Policy} {cfg : Config} {b : Impl p cfg.priceWidth} {s : Book}
  {k : Nat} {cs : List Command}

/-- Both rounded-up lengths fit the C++ intermediates. No usable slot
can alias the sentinel, including in the last short block. -/
theorem shared_bounds {n : Nat} (pos : 0 < n) (small : n < 2^32)
    (valid : (OrderStorage.shared k).Valid n) :
    let slots := (OrderStorage.shared k).slots n
    5*n+1 < 2^64 ∧ slots+7 < 2^64 ∧ n ≤ slots ∧ slots ≤ sentinel ∧
      Blocks.width slots ≤ 2^29 ∧
      ∀ i, i < Blocks.width slots → 8*i < slots ∧
        ∀ j, (Blocks.valid slots i).testBit j = true →
          j < 8 ∧ 8*i+j < slots ∧ 8*i+j < sentinel := by
  have bounds := OrderStorage.bounds valid small
  intro slots
  change n ≤ slots ∧ slots ≤ sentinel at bounds
  have maximum : sentinel = 4294967295 := rfl
  refine ⟨by omega, by omega, bounds.1, bounds.2, ?_, ?_⟩
  · unfold Blocks.width; omega
  · intro i inside
    unfold Blocks.width at inside
    refine ⟨by omega, ?_⟩
    intro j bit
    obtain ⟨lane, bound⟩ := (Blocks.valid_bit ..).mp bit
    exact ⟨lane, bound, Nat.lt_of_lt_of_le bound bounds.2⟩

/-- Direct indexing uses the same slot as the block and lane pair.
The padded array fits in a 64-bit byte count and each block starts at
a multiple of 64 bytes from the aligned base for either node size. -/
theorem shared_array_layout {slots bytes : Nat} (small : slots ≤ sentinel)
    (size : bytes = 32 ∨ bytes = 40) :
    let padded := Blocks.width slots * 8
    slots ≤ padded ∧ padded ≤ 2^32 ∧ padded * bytes < 2^64 ∧
      (∀ i, (8*i*bytes) % 64 = 0) ∧
      ∀ x, x < slots → x/8 < Blocks.width slots ∧
        8*(x/8) + x%8 = x ∧ (x+1)*bytes ≤ padded*bytes := by
  unfold Blocks.width
  unfold sentinel at small
  intro padded
  have bounds : slots ≤ padded ∧ padded ≤ 2^32 := by unfold padded; omega
  refine ⟨bounds.1, bounds.2, ?_, ?_, ?_⟩
  · rcases size with rfl | rfl <;> omega
  · intro i
    rcases size with rfl | rfl <;> omega
  · intro x inside
    exact ⟨by omega, by omega, Nat.mul_le_mul_right _ (by omega)⟩

/-- Each link of the free stack may use the first slot of its block.
Even the lane reserved by the single-vacancy cache is disjoint from it. -/
theorem Blocks.Arena.OK.stack_safe {slots : Nat} {a : Blocks.Arena} {xs : List Nat}
    (ok : Blocks.Arena.OK slots a xs) :
    Chain.follow a.empty a.empty.length (Chain.edge a.empty none) = some a.empty ∧
      ∀ i ∈ a.empty, 8*i < slots ∧ 8*i ∉ xs ∧ i ∉ a.support slots := by
  refine ⟨Chain.walk ok.once, ?_⟩
  intro i mem
  obtain ⟨lt, eq⟩ := (ok.stack _).mp mem
  have hit := Blocks.base_valid (Nat.lt_of_lt_of_le lt ok.bound)
  rw [← eq, ok.masks _ lt, Nat.add_zero] at hit
  exact ⟨hit.2.1, hit.2.2, fun active => (Blocks.Arena.mem_support.mp active).2.2 eq⟩

/-- Read the concrete shared pool invariant from the whole book. Both
sides share one arena. A transient reservation is never a live order. -/
theorem Rep.shared_layout (r : Rep cfg b s) (uses : p.storage = .shared k) :
    ∃ pool, b.orders = .shared pool ∧
      cfg.capacity ≤ pool.limit ∧ pool.limit ≤ sentinel ∧ pool.count = s.size ∧
      ∀ d, SharedPool.OK ((OrderStorage.shared k).slots cfg.capacity) pool
        ((b.items d).map Item.slot) := by
  have shared (d : Side) := r.orders d
  rw [uses] at shared
  have extract (d : Side) : ∃ pool, b.orders = .shared pool ∧
      SharedPool.OK ((OrderStorage.shared k).slots cfg.capacity) pool
        ((b.items d).map Item.slot) := by
    have ok := shared d
    generalize b.orders = os at ok ⊢
    cases ok with
    | shared h _ => exact ⟨_, rfl, h⟩
  obtain ⟨pool, eq, ok⟩ := extract .buy
  have bound := r.policy.storage
  rw [uses, ← ok.budget] at bound
  refine ⟨pool, eq, bound.1, bound.2, ?_, ?_⟩
  · rw [ok.count, List.length_map, r.item_count]
  · intro d
    obtain ⟨other, e, valid⟩ := extract d
    rw [eq, OrderPool.shared.injEq] at e
    rwa [e]

/-- For any valid slot budget, including a compact pool, execution of
an arbitrary finite log produces the logical events without a fault.
The returned state carries the allocator invariant for the next log. -/
theorem shared_blocks_refine (r : Rep cfg b s) (uses : p.storage = .shared k)
    (batch : Batch) (fits : ∀ c ∈ cs, Fits cfg c) :
    let expected := run cfg s cs
    ∃ out pool, applyReady cfg b batch cs = ⟨expected.2, some out⟩ ∧
      Rep cfg out expected.1 ∧ Observes cfg out expected.1 ∧
      out.orders = .shared pool ∧ pool.count = expected.1.size ∧
      (∀ d, SharedPool.OK ((OrderStorage.shared k).slots cfg.capacity) pool
        ((out.items d).map Item.slot)) ∧
      (∀ obs, History cfg s cs obs ↔ expected = obs) := by
  obtain ⟨out, result, post⟩ := run_refines r fits
  obtain ⟨pool, eq, _, _, count, layout⟩ := post.shared_layout uses
  exact ⟨out, pool, (apply_ready ..).trans result, post, observe_rep post,
    eq, count, layout, (log_correct r.wf fits).2⟩

/-- Run both allocators from empty with identical logical inputs. No
assumption about the returned slots, physical order or fragmentation. -/
theorem shared_flat_equivalent (ok : p.OK cfg) (uses : p.storage = .shared k)
    (batch : Batch) (fits : ∀ c ∈ cs, Fits cfg c) :
    let flat := {p with storage := OrderStorage.flat}
    let expected := run cfg empty cs
    ∃ a z, applyReady cfg (.init p cfg) batch cs = ⟨expected.2, some a⟩ ∧
      applyReady cfg (.init flat cfg) batch cs = ⟨expected.2, some z⟩ ∧
      Rep cfg a expected.1 ∧ Rep cfg z expected.1 ∧
      a.orders.size = z.orders.size ∧ (∀ d, a.best d = z.best d) ∧
      (∀ id, Impl.find cfg a id = Impl.find cfg z id) ∧
      a.visit = z.visit ∧ Impl.snapshot cfg a = Impl.snapshot cfg z := by
  have valid : Policy.OK {p with storage := .flat} cfg :=
    ⟨ok.1, ok.2.1, ok.2.2.1, ok.2.2.2.1, ok.2.2.2.2.1, True.intro⟩
  obtain ⟨a, _, left, ra, x, _⟩ := shared_blocks_refine (init_rep ok) uses batch fits
  obtain ⟨z, right, rz⟩ := run_refines (init_rep valid) fits
  have y := observe_rep rz
  exact ⟨a, z, left, (apply_ready ..).trans right, ra, rz, x.size.trans y.size.symm,
    fun d => (x.best d).trans (y.best d).symm, fun id => (x.find id).trans (y.find id).symm,
    x.visit.trans y.visit.symm, x.capture.trans y.capture.symm⟩

end Mazesoba.Storage
