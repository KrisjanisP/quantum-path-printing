module

public import PathPrinting.BudgetPlan

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Ten
open Balls Schedule

theorem clock_size {n L : ℕ} {θ U M : ℝ} (hL : (1024:ℝ) ≤ L)
    (hn : n ≤ 2^L) (hu : 1 ≤ U) (hu' : U ≤ L)
    (hm : M ≤ 2*(n:ℝ)^2) (ht : 1/(256*(L:ℝ)^90) ≤ θ) :
    2/(2:ℝ)^(128*L) ≤ θ/8 ∧
      4*U*(n*M)/θ ≤ (Calibration.clock (128*L))^2 := by
  let Z : ℝ := 2^L
  have hzL : (L:ℝ) ≤ Z := by
    dsimp [Z]
    exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self (n := L)))
  have hz : 1024 ≤ Z := le_trans hL hzL
  have hz0 : 0 < Z := by linarith
  have hl0 : 0 < (L:ℝ) := by linarith
  have hnZ : (n:ℝ) ≤ Z := by
    dsimp [Z]
    exact_mod_cast hn
  have hp : (2:ℝ)^(128*L) = Z^128 := by
    dsimp [Z]
    rw [mul_comm, pow_mul]
  have hLpow : (L:ℝ)^90 ≤ Z^90 := pow_le_pow_left₀ (by positivity) hzL _
  have htpos : 0 < θ := lt_of_lt_of_le (by positivity) ht
  have hinv : 16/θ ≤ 4096*Z^90 := by
    have h := (div_le_iff₀ (by positivity : 0 < 256*(L:ℝ)^90)).mp ht
    have h' : 16 ≤ θ*(4096*Z^90) := by nlinarith [mul_nonneg (le_of_lt htpos) (sub_nonneg.mpr hLpow)]
    exact (div_le_iff₀ htpos).2 (by nlinarith)
  have hz2 : 4096 ≤ Z^2 := by nlinarith
  have hz1 : 1 ≤ Z := by linarith
  have hpow : 4096 * Z^94 ≤ Z^128 := by
    have ha : 4096 * Z^94 ≤ Z^2 * Z^94 := mul_le_mul_of_nonneg_right hz2 (by positivity)
    have hb : Z^96 ≤ Z^128 := pow_le_pow_right₀ hz1 (by norm_num)
    calc
      _ ≤ Z^2 * Z^94 := ha
      _ = Z^96 := by rw [← pow_add]
      _ ≤ _ := hb
  have hn0 : 0 ≤ (n:ℝ) := by positivity
  have hnpow : (n:ℝ)^3 ≤ Z^3 := pow_le_pow_left₀ hn0 hnZ _
  have hU : U ≤ Z := le_trans hu' hzL
  have hU0 : 0 ≤ U := by linarith
  have hnum : 4*U*((n:ℝ)*M) ≤ 8*Z^4 := by
    have hnm : (n:ℝ)*M ≤ 2*(n:ℝ)^3 := by nlinarith [mul_le_mul_of_nonneg_left hm hn0]
    have hprod := mul_le_mul hU hnpow (by positivity : 0 ≤ (n:ℝ)^3) (le_of_lt hz0)
    nlinarith [mul_le_mul_of_nonneg_left hnm hU0]
  have hsmall : 16/θ ≤ Z^128 := by
    calc
      _ ≤ 4096*Z^90 := hinv
      _ ≤ 4096*Z^94 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz1 (by norm_num)) (by norm_num)
      _ ≤ _ := hpow
  constructor
  · rw [hp]
    have := (div_le_iff₀ htpos).mp hsmall
    have : 16 ≤ θ * Z^128 := by nlinarith
    apply (div_le_iff₀ (by positivity : 0 < Z^128)).2
    nlinarith
  · have hdiv : 4*U*((n:ℝ)*M)/θ ≤ (8*Z^4)/θ := div_le_div_of_nonneg_right hnum (le_of_lt htpos)
    have hbound : (8*Z^4)/θ ≤ Z^128 := by
      have hmulp := mul_le_mul_of_nonneg_left hinv (show 0 ≤ Z^4 by positivity)
      have hh : (8*Z^4)/θ ≤ 2048*Z^94 := by
        have heq : Z^94 = Z^4 * Z^90 := by rw [← pow_add]
        rw [heq]
        have he : (8*Z^4)/θ = (Z^4 * (16/θ))/2 := by ring
        rw [he]
        nlinarith
      exact le_trans hh (le_trans (by nlinarith [show 0 ≤ Z^94 by positivity]) hpow)
    calc
      _ ≤ Z^128 := le_trans hdiv hbound
      _ ≤ (Calibration.clock (128*L))^2 := by
        change Z^128 ≤ ((2:ℝ)^(128*L+1))^2
        rw [show (2:ℝ)^(128*L+1) = (2:ℝ)^(128*L)*2 by rw [pow_succ], hp]
        have h : 1 ≤ Z^128 := one_le_pow₀ hz1
        have aux (x : ℝ) (hx : 1 ≤ x) : x ≤ (x*2)^2 := by nlinarith
        exact aux _ h

end PathPrinting.Electrical.Ten

