import Mazesoba.Step

/-! A full book, partial fill, ID reuse, a sweep with a residual and two cancels. -/

namespace Mazesoba.Example

def cfg : Config := ⟨2, 3, .w64, .w64, 2⟩
def initial : Book := ⟨[], [⟨2, ⟨2⟩, ⟨2⟩⟩, ⟨0, ⟨2⟩, ⟨1⟩⟩]⟩
def partialBook : Book := ⟨[], [⟨2, ⟨2⟩, ⟨1⟩⟩, ⟨0, ⟨2⟩, ⟨1⟩⟩]⟩
def residual : Book := ⟨[⟨1, ⟨3⟩, ⟨1⟩⟩], []⟩
def buy (price qty : Nat) : Command := .limit ⟨0, ⟨1, ⟨price⟩, ⟨qty⟩⟩⟩

theorem five_commands :
    step cfg initial (buy 1 1) = ⟨initial, ⟨.capacity_exceeded, ⟨0⟩, ⟨0⟩⟩, []⟩ ∧
    step cfg initial (buy 3 1) =
      ⟨partialBook, ⟨.accepted, ⟨1⟩, ⟨0⟩⟩, [⟨2, 1, ⟨2⟩, ⟨1⟩⟩]⟩ ∧
    step cfg partialBook (buy 3 3) =
      ⟨residual, ⟨.accepted, ⟨2⟩, ⟨1⟩⟩, [⟨2, 1, ⟨2⟩, ⟨1⟩⟩, ⟨0, 1, ⟨2⟩, ⟨1⟩⟩]⟩ ∧
    step cfg residual (.cancel 1) = ⟨empty, ⟨.cancelled, ⟨0⟩, ⟨0⟩⟩, []⟩ ∧
    step cfg empty (.cancel 1) = ⟨empty, ⟨.unknown_id, ⟨0⟩, ⟨0⟩⟩, []⟩ := by
  decide

end Mazesoba.Example
