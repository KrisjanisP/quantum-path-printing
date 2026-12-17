module

public import PathPrinting.BudgetPlan
public import PathPrinting.BudgetMeter

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Ten
open Balls

theorem shot_size {N θ : ℝ} (hn : 1024 ≤ N) (ht : 1/(256*N^90) ≤ θ) :
    Real.log (2/Real.exp (-(N^5))) ≤ 2*N^200*(θ/8)^2 := by
  have hn0 : 0 < N := by linarith
  have hp90 : 0 < N^90 := by positivity
  have ht0 : 0 ≤ θ := le_trans (by positivity) ht
  have hlog : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  rw [Real.log_div (by norm_num : (2:ℝ) ≠ 0) (Real.exp_ne_zero _), Real.log_exp]
  have hsmall : (2048:ℝ)^2 ≤ N^3 := by
    have h3 : (1024:ℝ)^3 ≤ N^3 := pow_le_pow_left₀ (by norm_num) hn 3
    norm_num at h3 ⊢
    linarith
  have hp : N^5 * N^180 * N^3 ≤ N^200 := by
    have h1 : 1 ≤ N^12 := one_le_pow₀ (by linarith)
    have hp' : 0 ≤ N^5 * N^180 * N^3 := by positivity
    have := mul_le_mul_of_nonneg_left h1 hp'
    convert this using 1 <;> simp only [mul_one, ← pow_add]
  have ht' : 1 ≤ 256*N^90*θ := by
    have := (div_le_iff₀ (show 0 < 256*N^90 by positivity)).mp ht
    nlinarith
  have hsquare : 1 ≤ (256*N^90*θ)^2 := by nlinarith [sq_nonneg (256*N^90*θ-1)]
  have hpow : (N^90)^2 = N^180 := by rw [← pow_mul]
  have hN5 : 1 ≤ N^5 := one_le_pow₀ (by linarith)
  have hs : 1 ≤ 65536 * (N^180 * θ^2) := by
    rw [← hpow]
    nlinarith [hsquare]
  have hh : 64 ≤ N^3 * (N^180 * θ^2) := by
    have := mul_le_mul hsmall hs (by positivity : 0 ≤ (1:ℝ)) (by positivity : 0 ≤ N^3)
    nlinarith
  have hh' : 64*N^5 ≤ N^5 * (N^3 * (N^180 * θ^2)) := by
    nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ N^5 by positivity)]
  have hh'' : N^5 * (N^3 * (N^180 * θ^2)) ≤ N^200 * θ^2 := by
    have := mul_le_mul_of_nonneg_right hp (sq_nonneg θ)
    nlinarith
  nlinarith

theorem rate_size {N : ℝ} {P : Balls.Settings} (hn : 1024 ≤ N)
    (ht : 1/(256*N^90) ≤ P.θ) (hs : (P.shots:ℝ) = N^200)
    (hb : (P.bits:ℝ) = 128*N) : rate P ≤ N^250 := by
  have hn0 : 0 < N := by linarith
  have hp45 : 0 < N^45 := by positivity
  have hsq : (1/(16*N^45))^2 = 1/(256*N^90) := by
    have hp : (N^45)^2 = N^90 := by rw [← pow_mul]
    rw [← hp]
    field_simp
    ring
  have hroot : 1/(16*N^45) ≤ Real.sqrt P.θ := by
    apply Real.le_sqrt_of_sq_le
    rw [hsq]
    exact ht
  have hrootpos : 0 < Real.sqrt P.θ := lt_of_lt_of_le (by positivity) hroot
  have h2 : (1024:ℝ)^2 ≤ N^2 := pow_le_pow_left₀ (by norm_num) hn 2
  have h3 : 6*(128*N+2)*16 ≤ N^3 := by
    have hh := mul_le_mul_of_nonneg_right h2 (show 0 ≤ N by positivity)
    nlinarith [sq_nonneg (N-1024)]
  have hp : N^200 * N^3 * N^45 ≤ N^250 := by
    have h1 : 1 ≤ N^2 := one_le_pow₀ (by linarith)
    have hp' : 0 ≤ N^200 * N^3 * N^45 := by positivity
    have hh := mul_le_mul_of_nonneg_left h1 hp'
    convert hh using 1 <;> simp only [mul_one, ← pow_add]
  unfold rate
  rw [hs, hb]
  apply (div_le_iff₀ hrootpos).2
  have hh : N^200 * (6*(128*N+2)) ≤ N^250 / (16*N^45) := by
    apply (le_div_iff₀ (show 0 < 16*N^45 by positivity)).2
    have hx := mul_le_mul_of_nonneg_left h3 (show 0 ≤ N^200*N^45 by positivity)
    nlinarith
  have hy := mul_le_mul_of_nonneg_left hroot (show 0 ≤ N^250 by positivity)
  have hz : N^250 / (16*N^45) ≤ N^250 * Real.sqrt P.θ := by
    convert hy using 1; ring
  exact hh.trans hz

end PathPrinting.Electrical.Ten
