module

public import PathPrinting.PolyBlock
public import PathPrinting.GuardedBasis

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open Slots Comparison
open scoped GraphFlow
variable {V X B : Type} [Fintype V] [Fintype B] {G : SimpleGraph V} {s t : V}
  {p : G.Walk s t} {a w J : ℕ} {c : V → ℕ} {T : Option ℕ} {μ : PMF X}

theorem WalkReadout.Realizes.nonempty {L : WalkReadout V X} (h : L.Realizes J μ w) :
    Nonempty L.Slot := by
  by_contra he
  have := not_nonempty_iff.mp he
  have hn := h.1
  simp [EuclideanSpace.real_norm_sq_eq] at hn

namespace ClockReading

theorem layers (z : ClockReading p a c T X μ w) :
    let L := z.readout
    let b := precisionBits z.clock L.prec
    let k := precisionStages z.clock L.prec
    w = 2^k-1 ∧ (∀ i < k, GridFits b z.clock i) ∧
      byThreshold b (integerThreshold b z.clock) L.walk k =
        circuit b (1-1/z.clock) L.walk k :=
  ⟨z.readout_law.price, integer_layers z.clock z.readout.prec z.charge.1 z.readout.walk⟩

/-- This is the same unitary as in the measurement theorem, now tested
on arbitrary complex input in the zero-ancilla sector. -/
theorem block (z : ClockReading p a c T X μ w) (e : z.readout.Basis z.clock ↪ B) :
    let L := z.readout
    let b := precisionBits z.clock L.prec
    let k := precisionStages z.clock L.prec
    let t := 1-1/(z.clock:ℝ)
    (∀ x, zeroBlock L.walk b k t x = takeZero e (L.unitary z.clock e (putZero e x))) ∧
      ‖zeroBlock L.walk b k t - idealBlock L.walk t‖ ≤ 1/(2:ℝ)^L.prec := by
  have := z.readout_law.nonempty
  exact ⟨zeroBlock_spec _ z.readout.walk_norm e _,
    zeroBlock_error _ z.readout.walk_norm z.clock z.readout.prec z.charge.1⟩

end ClockReading
end PathPrinting.Forest
