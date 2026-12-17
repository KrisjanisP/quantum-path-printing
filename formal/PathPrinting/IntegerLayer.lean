module

public import PathPrinting.ClockArithmetic
public import PathPrinting.UnitaryFlags

@[expose] public section
noncomputable section
namespace PathPrinting

namespace Comparison
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Thresholds can be supplied one at a time in descending order.
The comparison register has the same width at every power. -/
def byThreshold (b : ℕ) (m : ℕ → ℕ) (U : H →L[ℝ] H) :
    (k : ℕ) → Wave b k H →ₗ[ℝ] Wave b k H
  | 0 => LinearMap.id
  | i+1 => stack (branch b (m i) i U true)
      ((byThreshold b m U i).comp (branch b (m i) i U false))

theorem byThreshold_eq (b k J : ℕ) (hJ : 2 ≤ J) (m : ℕ → ℕ)
    (hm : ∀ i < k, m i = integerThreshold b J i) (U : H →L[ℝ] H) :
    byThreshold b m U k = circuit b (1-1/J) U k := by
  induction k with
  | zero => rfl
  | succ i ih =>
    rw [byThreshold,circuit,ih (fun j hj => hm j (by omega)),hm i (by omega),
      integerThreshold_eq _ _ hJ]

theorem integer_layers (J a : ℕ) (hJ : 2 ≤ J) (U : H →L[ℝ] H) :
    let b := Slots.precisionBits J a
    let k := Slots.precisionStages J a
    (∀ i < k, GridFits b J i) ∧
      byThreshold b (integerThreshold b J) U k = circuit b (1-1/J) U k :=
  ⟨fun i _ => precision_grid J a hJ i,byThreshold_eq _ _ _ hJ _ (fun _ _ => rfl) U⟩

end Comparison

end PathPrinting
