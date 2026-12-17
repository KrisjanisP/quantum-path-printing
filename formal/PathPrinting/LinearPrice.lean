module

public import PathPrinting.InstallProbe

@[expose] public section
namespace PathPrinting.Electrical.Ten

theorem linear_price {α N : ℝ} {n d u : ℕ} {W : ℝ}
    (hn : 1 ≤ (n:ℝ)) (hlog : Real.log n ≤ N) (hN : 1024 ≤ N)
    (ha : 0 ≤ α) (hu : α ≤ u) (hd : d ≤ n) (hw : W ≤ 2*(n:ℝ)^2) :
    Real.exp (-(((u:ℝ)+810)*N)) * (N^800*Real.sqrt (d*W)) ≤ (n:ℝ)^(-α) := by
  have hnpos : 0 < (n:ℝ) := zero_lt_one.trans_le hn
  have hNpos : 0 < N := by linarith
  have hdn : (d:ℝ) ≤ n := by exact_mod_cast hd
  have hnlarge : (n:ℝ) ≤ 2*(n:ℝ)^2 := by
    nlinarith only [mul_nonneg hnpos.le (sub_nonneg.mpr hn), sq_nonneg (n:ℝ)]
  have hsqrt : Real.sqrt (d*W) ≤ 2*(n:ℝ)^2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc
      (d:ℝ)*W ≤ (d:ℝ)*(2*(n:ℝ)^2) := mul_le_mul_of_nonneg_left hw (by positivity)
      _ ≤ (2*(n:ℝ)^2)*(2*(n:ℝ)^2) :=
        mul_le_mul_of_nonneg_right (hdn.trans hnlarge) (by positivity)
      _ = (2*(n:ℝ)^2)^2 := (sq _).symm
  have hNexp : N ≤ Real.exp N := calc
    N = Real.exp (Real.log N) := (Real.exp_log hNpos).symm
    _ ≤ Real.exp N := Real.exp_le_exp.mpr (Real.log_le_self hNpos.le)
  have hnexp : (n:ℝ) ≤ Real.exp N := calc
    (n:ℝ) = Real.exp (Real.log n) := (Real.exp_log hnpos).symm
    _ ≤ Real.exp N := Real.exp_le_exp.mpr hlog
  have h2exp : (2:ℝ) ≤ Real.exp N := by linarith
  have hpoly : N^800*(2*(n:ℝ)^2) ≤ Real.exp (803*N) := by
    calc
      _ ≤ Real.exp N ^ 800 * (Real.exp N * Real.exp N ^ 2) := by gcongr
      _ = Real.exp N ^ 803 := by ring
      _ = _ := by simpa only [Nat.cast_ofNat] using (Real.exp_nat_mul N 803).symm
  rw [Real.rpow_def_of_pos hnpos]
  calc
    _ ≤ Real.exp (-(((u:ℝ)+810)*N)) * (N^800*(2*(n:ℝ)^2)) := by gcongr
    _ ≤ Real.exp (-(((u:ℝ)+810)*N)) * Real.exp (803*N) :=
      mul_le_mul_of_nonneg_left hpoly (Real.exp_nonneg _)
    _ = Real.exp (-(((u:ℝ)+810)*N) + 803*N) := (Real.exp_add ..).symm
    _ ≤ Real.exp (Real.log n * -α) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [hNpos.le, mul_nonneg hNpos.le (sub_nonneg.mpr hu),
        mul_nonneg ha (sub_nonneg.mpr hlog)]

end PathPrinting.Electrical.Ten
