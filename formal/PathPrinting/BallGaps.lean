module

public import PathPrinting.BallEstimate

@[expose] public section
noncomputable section
namespace PathPrinting.Balls

theorem score_gap {α γ d H : ℝ} (ha : 0 < α) (ha' : α ≤ 1)
    (hg : 0 < γ) (hd : 0 < d) (hh : d ≤ H) (hu : H ≤ 32*d/γ) :
    α*γ/1152 ≤ α*d/(36*H) ∧
      α*d/(36*H) ≤ H/(H+(1+α/4)*d) - H/(H+(1+α/2)*d) := by
  have hH : 0 < H := lt_of_lt_of_le hd hh
  have hγ : H*γ ≤ 32*d := (le_div_iff₀ hg).mp hu
  have hA : 0 < H+(1+α/4)*d := by positivity
  have hB : 0 < H+(1+α/2)*d := by positivity
  have hAd : H+(1+α/4)*d ≤ 3*H := by nlinarith
  have hBd : H+(1+α/2)*d ≤ 3*H := by nlinarith
  have hprod : (H+(1+α/4)*d)*(H+(1+α/2)*d) ≤ 9*H^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hAd) (sub_nonneg.mpr hBd)]
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < 36*H)).2
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hγ)]
  · have hfrac : H/(H+(1+α/4)*d) - H/(H+(1+α/2)*d) =
        (H*α*d/4)/((H+(1+α/4)*d)*(H+(1+α/2)*d)) := by
      field_simp; ring
    rw [hfrac]
    apply (div_le_div_iff₀ (by positivity : 0 < 36*H) (mul_pos hA hB)).2
    nlinarith [mul_nonneg (mul_nonneg ha.le hd.le) (sub_nonneg.mpr hprod)]

theorem signal_gaps {l : ℝ} (hl : 0 < l) (hu : l ≤ 1/4) :
    1/(1+2*l) + l/8 < 1/(1+l) ∧
      1/(1+4*l) + l/8 < 1/(1+2*l) := by
  have h1 : 0 < 1+l := by positivity
  have h2 : 0 < 1+2*l := by positivity
  have h4 : 0 < 1+4*l := by positivity
  have hp1 : (1+l)*(1+2*l) ≤ 4 := by nlinarith [sq_nonneg l]
  have hp2 : (1+2*l)*(1+4*l) ≤ 4 := by nlinarith [sq_nonneg l]
  constructor
  · have h : l/8 < l/((1+l)*(1+2*l)) := by
      apply (div_lt_div_iff₀ (by norm_num : (0:ℝ) < 8) (mul_pos h1 h2)).2
      nlinarith
    have he : 1/(1+l) - 1/(1+2*l) = l/((1+l)*(1+2*l)) := by
      field_simp; ring
    linarith
  · have h : l/8 < 2*l/((1+2*l)*(1+4*l)) := by
      apply (div_lt_div_iff₀ (by norm_num : (0:ℝ) < 8) (mul_pos h2 h4)).2
      nlinarith
    have he : 1/(1+2*l) - 1/(1+4*l) = 2*l/((1+2*l)*(1+4*l)) := by
      field_simp; ring
    linarith

theorem mass_gap {γ d H R : ℝ} (hg : 0 < γ) (hd : 0 < d)
    (hh : d ≤ H) (hu : H ≤ 32*d/γ) (hr : 0 ≤ R) (hr' : R ≤ 2*d) :
    γ^2/512 + γ^2/10000 ≤ H/(H+R)^2*(γ*d) := by
  have hH : 0 < H := lt_of_lt_of_le hd hh
  have hγ : H*γ ≤ 32*d := (le_div_iff₀ hg).mp hu
  have hR : 0 < H+R := by linarith
  have hsq : (H+R)^2 ≤ 9*H^2 := by nlinarith [sq_nonneg (H+R), sq_nonneg (3*H-(H+R))]
  have hlow : γ^2/288 ≤ γ*d/(9*H) := by
    apply (le_div_iff₀ (by positivity : 0 < 9*H)).2
    nlinarith [mul_nonneg hg.le (sub_nonneg.mpr hγ)]
  have hmid : γ*d/(9*H) ≤ H/(H+R)^2*(γ*d) := by
    have he : H/(H+R)^2*(γ*d) = (H*(γ*d))/(H+R)^2 := by ring
    rw [he]
    apply (div_le_div_iff₀ (by positivity : 0 < 9*H) (sq_pos_of_pos hR)).2
    nlinarith [mul_nonneg (mul_nonneg hg.le hd.le) (sub_nonneg.mpr hsq)]
  have : γ^2/512 + γ^2/10000 ≤ γ^2/288 := by nlinarith [sq_nonneg γ]
  exact this.trans (hlow.trans hmid)

end PathPrinting.Balls
