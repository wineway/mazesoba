import Mazesoba.Storage.Budget

namespace Mazesoba.Storage

variable {p : Policy} {cfg : Config} {s : Book} {b : Impl p cfg.priceWidth}
  {d : Side} {key : Nat} {a : Creation p cfg.priceWidth}

def Impl.upfront (b : Impl p cfg.priceWidth) (d : Side) (key : Nat) :=
  if (b.lane d).cache.map Row.key = some key then 0 else (b.lane d).index.upfront key

theorem creation_charge (r : Rep cfg b s) (fits : key < 2^cfg.priceWidth.bits)
    (done : getLevel cfg b d key = some a) :
    (b.lane d).index.nodes + b.upfront d key ≤ a.index.nodes := by
  simp only [getLevel, Index.fetch_ok (r.lane d).index fits] at done
  rw [Impl.upfront]
  split at done
  next cached =>
    cases done
    rw [if_pos cached]
    exact Nat.le_refl _
  next missed =>
    rw [if_neg missed]
    cases h : Rows.find key (b.lane d).index.rows with
    | some row =>
      rw [h] at done
      obtain ⟨idx, put, rfl⟩ := Option.map_eq_some.mp done
      have eq := ((Rows.find_key_iff (r.lane d).index.sorted).mp h).2
      subst key
      exact Index.increase (r.lane d).index fits put
    | none =>
      rw [h] at done
      cases take : b.levels.acquire cfg.capacity with
      | none => rw [take] at done; contradiction
      | some pair =>
        obtain ⟨slot, pool⟩ := pair
        rw [take] at done
        obtain ⟨idx, put, rfl⟩ := Option.map_eq_some.mp done
        exact Index.increase (r.lane d).index fits put

def Impl.nodeCount {w : Width} (b : Impl p w) := Arena.used b.trees

theorem node_count (b : Impl p cfg.priceWidth) (d : Side) :
    b.nodeCount = (b.lane d).index.nodes + (b.lane d.flip).index.nodes := by
  rw [Impl.nodeCount, Impl.trees, Index.paired]
  cases d
  · rfl
  · exact Nat.add_comm ..

/-- Descent allocates monotonically, so this covers every intermediate
acquisition, including both root allocations and splits on a price hit.
The argument ranges over all possible live slot assignments. -/
theorem get_level_allocates (r : Rep cfg b s) (room : s.size < cfg.capacity)
    (fits : key < 2^cfg.priceWidth.bits) (d : Side) :
    let cap := p.capacity cfg.priceWidth cfg.capacity
    ∃ a, getLevel cfg b d key = some a ∧ Created cfg b d key a ∧
      let peak := a.index.nodes + (b.lane d.flip).index.nodes
      b.nodeCount + b.upfront d key ≤ peak ∧ peak + 2 ≤ cap ∧
      ∀ (pool : Pool) (live : List Nat), Pool.OK cap pool live → live.length = b.nodeCount →
        ∀ k, k ≤ peak - b.nodeCount →
          ∃ slots next, Arena.acquireMany cap k pool = some (slots, next) ∧
            slots.length = k ∧ Pool.OK cap next (slots ++ live) ∧
            ∀ slot ∈ slots, slot < cap ∧ slot < sentinel := by
  obtain ⟨a, he, ok⟩ := get_level_ok r room fits d
  have low := creation_charge r fits he
  have count := ok.pool.room
  rw [List.length_map, List.length_append] at count
  have high := Index.forest ok.valid (r.lane d.flip).index cfg.capacity count
  rw [Index.paired] at high
  refine ⟨a, he, ok, ?_, high, ?_⟩
  · rw [node_count b d]; omega
  · intro pool live valid len k part
    have start := node_count b d
    obtain ⟨slots, next, alloc, length, post⟩ := Arena.batch valid (k := k) (by omega)
    refine ⟨slots, next, alloc, length, post, fun slot mem => ?_⟩
    exact post.safe (Arena.addressable p _ r.cfgOK.2.2.2) (List.mem_append_left _ mem)

namespace Arena

def releaseMany (heap : Pool) : List Nat → Option Pool
  | [] => some heap
  | i :: is => (heap.release i).bind fun next => releaseMany next is

/-- The free stack may receive any distinct slots removed by merges and
root contraction. Reacquiring them in reverse restores the original pool. -/
theorem release_many {n : Nat} {pool : Pool} {gone left : List Nat}
    (ok : Pool.OK n pool (gone ++ left)) :
    ∃ next, releaseMany pool gone = some next ∧ Pool.OK n next left ∧
      acquireMany n gone.length next = some (gone.reverse, pool) := by
  induction gone generalizing pool with
  | nil => exact ⟨pool, rfl, ok, rfl⟩
  | cons i is ih =>
    rw [List.cons_append] at ok
    obtain ⟨p', drop, valid, take⟩ := Pool.release_ok ok List.mem_cons_self
    rw [List.erase_cons_head] at valid
    obtain ⟨next, more, post, undo⟩ := ih valid
    have last (k : Nat) (fromHeap : Pool) (xs : List Nat)
        (he : acquireMany n k fromHeap = some (xs, p')) :
        acquireMany n (k+1) fromHeap = some (xs ++ [i], pool) := by
      induction k generalizing fromHeap xs with
      | zero =>
        rw [acquireMany] at he
        cases he
        simp [acquireMany, take]
      | succ k rec =>
        rw [acquireMany] at he ⊢
        cases first : fromHeap.acquire n with
        | none => rw [first] at he; contradiction
        | some pair =>
          obtain ⟨j, tail⟩ := pair
          rw [first] at he
          obtain ⟨⟨ys, after⟩, step, eq⟩ := Option.map_eq_some.mp he
          cases eq
          simp [rec _ _ step]
    exact ⟨next, by simp [releaseMany, drop, more], post,
      by rw [List.reverse_cons]; exact last _ _ _ undo⟩

end Arena
end Mazesoba.Storage
