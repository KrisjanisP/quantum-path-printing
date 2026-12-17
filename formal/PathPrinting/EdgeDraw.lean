module

public import PathPrinting.Precision
public import PathPrinting.Draw

@[expose] public section
noncomputable section
namespace PathPrinting.Slots

variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D]

omit [Fintype V] in
theorem Layout.minus_bound (L : Layout V Bool E D) (J a : ℕ) (hJ : 2 ≤ J) (H : ℝ) :
    ‖L.finiteMinus (precisionBits J a) (precisionStages J a) H J‖ ≤ 1 := by
  have hj : (2:ℝ) ≤ J := by exact_mod_cast hJ
  exact L.finiteState_norm_le _ _ _ _ _ _ _ (clock_z hj).1.le (clock_z hj).2.le
    (signs_norm_le _ (Or.inr rfl))

/-- The finite-stage walk, including failed comparisons and tags other
than edges in the null outcome. The distribution is independent of the
electric flow used later to bound its event probabilities. -/
def Layout.edgeDraw (L : Layout V Bool E D) (J a : ℕ) (hJ : 2 ≤ J) (H : ℝ) :
    PMF (Option E) :=
  Events.draw (edgeTag Bool E D)
    (L.finiteMinus (precisionBits J a) (precisionStages J a) H J)
    (L.minus_bound J a hJ H)

theorem Layout.edgeDraw_error [MeasurableSpace (Option E)] [MeasurableSingletonClass (Option E)]
    (L : Layout V Bool E D) (J a : ℕ) (hJ : 2 ≤ J) {c : V → ℝ} {H : ℝ}
    (hh : 0 < H) (hv : L.Valid c H) (hc : ∀ v, 0 ≤ c v)
    {F : E → ℝ} (hF : Flow.Electric L.G (L.pin true) (L.pin false) F)
    (S : Set (Option E)) :
    |(L.edgeDraw J a hJ H).toMeasure.real S - edgeLaw H F S| ≤
      2 * ‖L.twoState H J 1‖ + 2 / (2:ℝ)^a := by
  rw [edgeDraw, Events.draw_real]
  exact L.precision_finiteMinus_sample J a hJ c H hh hv hc F hF S

end PathPrinting.Slots
