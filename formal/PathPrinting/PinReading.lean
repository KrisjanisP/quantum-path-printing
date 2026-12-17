module

public import PathPrinting.PinImage
public import PathPrinting.ReadoutLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.ClockReading
open Physical Slots
open scoped GraphFlow
variable {V X : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {a w d : ℕ} {c : V → ℕ} {T : Option ℕ} {μ : PMF X}

/-- Every address, including an erroneous choice of endpoints. Distinct
pin labels still have distinct bit strings even if their owners agree. -/
theorem prepared (z : ClockReading p a c T X μ w) (e : z.readout.Slot ↪ Word d) :
    Prepared e z.readout.α z.readout.s := by
  cases z with
  | scale i j => exact prepare_two e (probeSign_eq j.2)
  | root u σ j _ => exact prepare_two e (probeSign_eq j.2)
  | test l i =>
    rcases i with t | ⟨i,⟨E,x,y⟩ | ⟨j,f,x,y⟩⟩
    · exact prepare_one e
    · exact prepare_one e
    · exact prepare_two e (Or.inr rfl)
  | label l q i _ => rcases i with t | ⟨i,j⟩ <;> exact prepare_one e
  | edge l i => exact prepare_two e (Or.inr rfl)

end PathPrinting.Forest.ClockReading
