module

public import PathPrinting.InstallNoise

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Rules

theorem Fit.tail_size {R : Rules} {L : ℕ} (h : R.Fit)
    (hn : (1024:ℝ) ≤ L) (hp : 1/passageRate R.γ R.d ≤ L) :
    R.tail (L^6) ≤ 1/(L:ℝ)^10 := by
  have hp0 : 0 < passageRate R.γ R.d := by
    have := h.gamma
    have := h.depth.1
    unfold passageRate
    positivity
  have hb : 0 ≤ 1-passageRate R.γ R.d := by nlinarith [h.cap]
  have hL : 0 < (L:ℝ) := by linarith
  have hLp : 1 ≤ (L:ℝ) * passageRate R.γ R.d := by
    have := (div_le_iff₀ hp0).mp hp
    nlinarith
  have hpow : (L:ℝ)^5 ≤ passageRate R.γ R.d * ((L:ℝ)^6+1) := by
    have hx := mul_le_mul_of_nonneg_right hLp (show 0 ≤ (L:ℝ)^5 by positivity)
    have hy : 0 ≤ passageRate R.γ R.d := hp0.le
    nlinarith [show (L:ℝ)^6 = (L:ℝ) * (L:ℝ)^5 by ring]
  have hlog : Real.log (L:ℝ) ≤ (L:ℝ) := by
    linarith [Real.log_le_sub_one_of_pos hL]
  have hbig : 10 * Real.log (L:ℝ) ≤ passageRate R.γ R.d * ((L:ℝ)^6+1) := by
    have hL2 : 10 * (L:ℝ) ≤ (L:ℝ)^5 := by
      nlinarith [sq_nonneg ((L:ℝ)^2-10), sq_nonneg ((L:ℝ)^2-(L:ℝ))]
    nlinarith
  have he : 1-passageRate R.γ R.d ≤ Real.exp (-passageRate R.γ R.d) := by
    linarith [Real.add_one_le_exp (-passageRate R.γ R.d)]
  have ht := pow_le_pow_left₀ hb he (L^6+1)
  unfold tail
  calc
    (1-passageRate R.γ R.d)^(L^6+1) ≤
        Real.exp (-passageRate R.γ R.d)^(L^6+1) := ht
    _ = Real.exp (-(passageRate R.γ R.d * ((L:ℝ)^6+1))) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    _ ≤ Real.exp (-(10*Real.log (L:ℝ))) := Real.exp_le_exp.mpr (by linarith)
    _ = 1/(L:ℝ)^10 := by
      rw [show -(10*Real.log (L:ℝ)) = -((10:ℕ):ℝ)*Real.log (L:ℝ) by norm_num]
      rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hL]
      simp

end PathPrinting.Electrical.Rules
