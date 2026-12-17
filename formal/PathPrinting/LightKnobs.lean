module

public import PathPrinting.GoodLast

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Confidence

variable {R : Rules}

theorem Rules.Fit.fraction_pos (hf : R.Fit) : 0 < fractionFloor R.q := by
  unfold fractionFloor
  have := hf.pos
  positivity

theorem Rules.Fit.depth (hf : R.Fit) :
    0 < R.d ∧ R.d ≤ fractionFloor R.q * R.γ := by
  have hg := hf.gamma
  have hu := hf.unit
  have ht := hf.pos
  have hd := hf.cutoff
  have ha : R.a ≤ 1 := by
    unfold Rules.a
    nlinarith [sq_nonneg (R.γ - 1)]
  have hp : 0 < R.d := by
    unfold Rules.d
    have := hf.band
    positivity
  refine ⟨hp, ?_⟩
  unfold Rules.d Rules.b fractionFloor
  apply (div_le_iff₀ (by linarith : 0 < 2 * R.D₀)).2
  nlinarith [mul_nonneg ht.le hg.le,
    mul_nonneg (mul_nonneg ht.le hg.le) (sub_nonneg.mpr ha)]

theorem Rules.Fit.cap (hf : R.Fit) : (passageRate R.γ R.d)^2 ≤ 1 := by
  have hd := hf.depth
  have ht := hf.small
  have hg := hf.gamma
  have hu := hf.unit
  have hflo : fractionFloor R.q ≤ 1 := by
    unfold fractionFloor
    linarith
  have hd1 : R.d ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hflo) hg.le,
      mul_nonneg (sub_nonneg.mpr hu) hf.fraction_pos.le]
  have hp : 0 ≤ passageRate R.γ R.d := by
    unfold passageRate
    positivity
  have hp1 : passageRate R.γ R.d ≤ 1 := by
    unfold passageRate
    nlinarith [sq_nonneg (R.d - 1), mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg R.d)]
  nlinarith

theorem Rules.Fit.rate_pos (hf : R.Fit) : 0 < R.rate := by
  have := hf.gamma
  have := hf.depth.1
  unfold Rules.rate rejectRate passageRate
  positivity

theorem Rules.Fit.hits {n w : ℝ} (hf : R.Fit) (hn : 0 < n)
    (hl : R.d*n ≤ w) (hu : w ≤ n) :
    passageRate R.γ R.d ≤ hitRate R.γ w n ∧ hitRate R.γ w n ≤ 1 := by
  have hd := hf.depth
  have ht := hf.small
  have hg := hf.gamma
  have hgu := hf.unit
  have hflo : fractionFloor R.q ≤ 1 := by
    unfold fractionFloor
    linarith
  have hd1 : R.d ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hflo) hg.le,
      mul_nonneg (sub_nonneg.mpr hgu) hf.fraction_pos.le]
  have hw : 0 ≤ w := le_trans (mul_nonneg hd.1.le hn.le) hl
  constructor
  · unfold passageRate hitRate
    apply (le_div_iff₀ (by positivity : 0 < 2048*n)).2
    nlinarith [mul_nonneg hg.le (sub_nonneg.mpr hl),
      mul_nonneg hg.le (mul_nonneg hn.le (mul_nonneg hd.1.le (sub_nonneg.mpr hd1)))]
  · unfold hitRate
    apply (div_le_iff₀ (by positivity : 0 < 2048*n)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hgu) hw,
      mul_nonneg hg.le (sub_nonneg.mpr hu)]

end PathPrinting.Electrical
