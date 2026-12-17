module

public import PathPrinting.CrossBalance
public import PathPrinting.BandRatio

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks
open SimpleGraph GraphFlow Electrical
open scoped GraphFlow

variable {V : Type*} [Fintype V] {D : SimpleGraph V} {x y v : V} {f : V → ℝ}
    {N : Flow.Net V D.edgeSet} {A B : D.edgeSet → ℝ}
    {H R ε a b : ℝ}

/-- In the tolerance gap either answer is allowed. -/
def Label (f : V → ℝ) (v : V) (b : Bool) : Prop :=
  if b then 9/20 ≤ f v else f v ≤ 11/20

theorem decode_antitone (hH : 0 < H) : Antitone (decodeR H) := by
  intro u v huv
  have hlo : (0:ℝ) < min 1 (max (1/2) u) := by positivity
  exact mul_le_mul_of_nonneg_left (sub_le_sub
    (one_div_le_one_div_of_le hlo (min_le_min le_rfl (max_le_max le_rfl huv))) le_rfl) hH.le

/-- Comparing the two signals removes the common R term from the
coordinate formula. No estimate of R or division by it is needed. -/
theorem Potential.compare (hf : Potential D x y f) (hR : IsResistance D x y R)
    (hN : IsOrientation D N) (hA : Flow.Electric N x v A) (hB : Flow.Electric N y v B)
    (hH : 0 < H) (ha : Flow.energy A ≤ H) (hb : Flow.energy B ≤ H)
    (he : 80*H*ε ≤ R) (hu : |a - H/(H+Flow.energy A)| ≤ ε)
    (hv : |b - H/(H+Flow.energy B)| ≤ ε) : Label f v (decide (b ≤ a)) := by
  obtain ⟨F,hF,hE,hg⟩ := pinned_gradient hf.minimal hf.left hf.right hR N hN
  have hd := Flow.electric_coordinate hF hg hA hB
  rw [hE,hf.left] at hd
  have h₁ := abs_le.mp (decodeR_error hH (Flow.energy_nonneg A) ha hu)
  have h₂ := abs_le.mp (decodeR_error hH (Flow.energy_nonneg B) hb hv)
  by_cases h : b ≤ a
  · simp only [Label,decide_eq_true h,↓reduceIte]
    apply le_of_mul_le_mul_left _ hR.1
    linarith only [he,hd,h₁.1,h₂.2,decode_antitone hH h]
  · simp only [Label,decide_eq_false h,Bool.false_eq_true,↓reduceIte]
    apply le_of_mul_le_mul_left _ hR.1
    linarith only [he,hd,h₁.2,h₂.1,decode_antitone hH (le_of_not_ge h)]

end PathPrinting.Blocks
