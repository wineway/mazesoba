import Mazesoba.Proofs.Bounded
import Mazesoba.Proofs.Replay

namespace Mazesoba.Words

variable {cfg a b : Config} {s : Book} {c : Command} {cs : List Command}

theorem decode_encode_order {o : Order} (fits : o.Fits cfg) :
    (encodeOrder cfg o).decode = o := by
  obtain ⟨hi, hp, hq⟩ := fits
  simp [encodeOrder, WOrder.decode, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq]

theorem decode_encode_book (wf : WF cfg s) : (encodeBook cfg s).decode = s := by
  have same (xs : List Order) (valid : ∀ o ∈ xs, o.Valid cfg) :
      (xs.map (encodeOrder cfg)).map WOrder.decode = xs := by
    rw [List.map_map]
    exact List.map_congr_left (g := id) (fun o ho => decode_encode_order (valid o ho).1)
      |>.trans (List.map_id _)
  simp only [encodeBook, WBook.decode, same s.bids wf.ownValid, same s.asks wf.oppValid]

theorem decode_encode_command (fits : Fits cfg c) :
    (encodeCommand cfg c).decode = c := by
  cases c with
  | cancel id =>
    change id < 2^64 at fits
    simp [encodeCommand, WCommand.decode, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  | limit e =>
    change e.order.Fits cfg at fits
    simp [encodeCommand, WCommand.decode, decode_encode_order fits]

/-- Encode only representable inputs. No truncation is part of matching. -/
theorem encoded_run (wf : WF cfg s) (fits : ∀ c ∈ cs, Fits cfg c) :
    wRun (encodeBook cfg s) (cs.map (encodeCommand cfg)) = run cfg s cs := by
  rw [decode_run, decode_encode_book wf, List.map_map]
  have eq : cs.map (WCommand.decode ∘ encodeCommand cfg) = cs :=
    (List.map_congr_left (g := id) (fun c hc => decode_encode_command (fits c hc))).trans
      (List.map_id _)
  rw [eq]

private theorem step_capacity (cap : a.capacity = b.capacity) (s : Book) (c : Command) :
    step a s c = step b s c := by
  cases c <;> simp [step, execute, cap]

private theorem run_capacity (cap : a.capacity = b.capacity) (s : Book) (cs : List Command) :
    run a s cs = run b s cs := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih => simp only [run, step_capacity cap, ih]

/-- Any two of the four price and quantity width pairs agree on their
common domain. Equality is on scaled integers. Interpreting the units also
requires the same precisions. -/
theorem widths_agree (cap : a.capacity = b.capacity) (wa : WF a s) (wb : WF b s)
    (fa : ∀ c ∈ cs, Fits a c) (fb : ∀ c ∈ cs, Fits b c) :
    wRun (encodeBook a s) (cs.map (encodeCommand a)) =
      wRun (encodeBook b s) (cs.map (encodeCommand b)) := by
  rw [encoded_run wa fa, encoded_run wb fb, run_capacity cap]

/-- The capacity and actual entry count both fit the 32-bit snapshot header.
A hypothetical overflowing proposal is never stored as a checkpoint. -/
theorem capture_count_fits (ok : CfgOK cfg) (wf : WF cfg s) :
    (capture cfg s).meta.capacity < 2^32 ∧
    (capture cfg s).meta.count = (capture cfg s).entries.length ∧
    (capture cfg s).meta.count < 2^32 := by
  exact ⟨ok.2.2.2, (length_entries s).symm, Nat.lt_of_le_of_lt wf.capacity ok.2.2.2⟩

theorem cross_width_restore (s : Book)
    (diff : a.priceWidth ≠ b.priceWidth ∨ a.qtyWidth ≠ b.qtyWidth) :
    restore b empty (capture a s) = (.incompatible, empty) := by
  have width {u v : Width} (eq : u.bits = v.bits) : u = v := by
    cases u <;> cases v <;> simp_all [Width.bits]
  have mismatch : header a s.size ≠ header b s.size := by
    intro eq
    rcases diff with hp | hq
    · exact hp (width (congrArg Header.priceBits eq))
    · exact hq (width (congrArg Header.qtyBits eq))
  simp [restore, capture, show (header a s.size).count = s.size by rfl, mismatch]

end Mazesoba.Words
