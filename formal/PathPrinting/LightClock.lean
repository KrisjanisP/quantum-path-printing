module

public import PathPrinting.LightPrecision

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Balls Schedule

theorem fixed_precision {θ s ε : ℝ} (ht : 0 < θ) (ht' : θ ≤ 1/100)
    (hs : 0 < s) (he : 0 < ε) (g J K a : ℕ) (W : ℝ) :
    ∃ P : Settings, Precision P ∧ P.exponent = g ∧ P.levels = J ∧
      P.θ = θ ∧ P.η ≤ s ∧
      W/P.θ ≤ (Calibration.clock P.clocks)^2 ∧
      ((J:ℝ)+2)*P.batchRisk + a*((K:ℝ)+5)*P.η ≤ ε/2 := by
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt (W/θ) (by norm_num : (1:ℝ) < 2)
  let d : ℝ := ((J:ℝ)+2)*(Fintype.card (Index l):ℝ)+a*((K:ℝ)+5)+1
  have hd : 0 < d := by dsimp [d]; positivity
  let v : ℝ := min s ((ε/2)/d)
  have hv : 0 < v := by dsimp [v]; positivity
  have hvs : v ≤ s := min_le_left _ _
  have hvd : v ≤ (ε/2)/d := min_le_right _ _
  obtain ⟨Q, hprec, hg, hj, hc, hθ, hη⟩ := precision_at ht ht' hv g J l
  have hclock : W/θ ≤ (Calibration.clock l)^2 := by
    have hpow : 0 < (2:ℝ)^l := by positivity
    have hpow1 : 1 ≤ (2:ℝ)^l := one_le_pow₀ (by norm_num)
    simp only [Calibration.clock, pow_succ]
    nlinarith
  have hbudget : (((J:ℝ)+2)*(Fintype.card (Index l):ℝ)+a*((K:ℝ)+5))*v ≤ ε/2 := by
    have hmul := (le_div_iff₀ hd).mp hvd
    have : 0 ≤ v := hv.le
    dsimp [d] at hmul
    nlinarith
  refine ⟨Q, hprec, hg, hj, hθ, ?_, ?_, ?_⟩
  · rw [hη]; exact hvs
  · simpa [hθ, hc] using hclock
  · simpa [Settings.batchRisk, hc, hη, mul_add, add_mul, mul_assoc] using hbudget

theorem clock_precision {s ε : ℝ} (hs : 0 < s) (he : 0 < ε)
    (g J K a : ℕ) (W : ℝ) :
    ∃ P : Settings, Precision P ∧ P.exponent = g ∧ P.levels = J ∧
      P.θ ≤ s ∧ P.η ≤ s ∧ 4*Real.sqrt P.θ+P.θ/8 ≤ s ∧
      W/P.θ ≤ (Calibration.clock P.clocks)^2 ∧
      ((J:ℝ)+2)*P.batchRisk + a*((K:ℝ)+5)*P.η ≤ ε/2 := by
  obtain ⟨P, hp, _, _, _, hθs, _, hroot⟩ :=
    precision_exists hs (by norm_num : (0:ℝ) < 1) g J 0
  obtain ⟨Q, hq, hg, hj, hθ, hη, hc, hb⟩ :=
    fixed_precision hp.pos hp.small hs he g J K a W
  exact ⟨Q, hq, hg, hj, hθ ▸ hθs, hη, hθ ▸ hroot, hc, hb⟩

end PathPrinting.Electrical
