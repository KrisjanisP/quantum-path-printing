module

public import PathPrinting.BallLogBudget
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
namespace PathPrinting.Balls

variable {A N k : ℕ} {a α C : ℝ}

def widthLog (N : ℕ) := Nat.clog 2 (N+1)

def logPrice (N k : ℕ) (α a C : ℝ) :=
  (200001 + α⁻¹ + a + C)^550 * (widthLog N:ℝ)^((k+1)*550)

theorem confidence_range (hn : 1 ≤ N) (ha : 0 ≤ a) :
    0 < (N:ℝ)^(-a) ∧ (N:ℝ)^(-a) ≤ 1 := by
  have h : (1:ℝ) ≤ N := by exact_mod_cast hn
  exact ⟨Real.rpow_pos_of_pos (by linarith) _,
    Real.rpow_le_one_of_one_le_of_nonpos h (by linarith)⟩

theorem widthLog_bound (hn : 1 ≤ N) :
    1 ≤ (widthLog N:ℝ) ∧ Real.log N ≤ widthLog N := by
  have h : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hp : (N:ℝ)+1 ≤ (2:ℝ)^widthLog N := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (N+1)
  have he := Real.log_le_log (by linarith : 0 < (N:ℝ)) (by linarith : (N:ℝ) ≤ (2:ℝ)^widthLog N)
  rw [Real.log_pow] at he
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  refine ⟨?_,he.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hl)⟩
  exact_mod_cast Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < N+1)

/-- In the paper's regime of fixed α and failure `N^(-a)`, a degree-k
bound on A gives an explicit power of the logarithm. -/
theorem logPrice_bound (hn : 1 ≤ N) (ha : 0 ≤ a) (hα : 0 < α) (hc : 0 ≤ C)
    (hA : (A:ℝ) ≤ C*(widthLog N:ℝ)^k) :
    (size N A α ((N:ℝ)^(-a))).val^550 ≤ logPrice N k α a C := by
  obtain ⟨hu,hl⟩ := widthLog_bound hn
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have he : |Real.log ((N:ℝ)^(-a))| ≤ a * widthLog N := by
    rw [Real.log_rpow hp,neg_mul,abs_neg,abs_of_nonneg (mul_nonneg ha
      (Real.log_nonneg (by exact_mod_cast hn)))]
    exact mul_le_mul_of_nonneg_left hl ha
  have h1 := one_le_pow₀ (n := k+1) hu
  have h2 : (widthLog N:ℝ) ≤ (widthLog N:ℝ)^(k+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hu (by omega : 1 ≤ k+1)
  have h3 := pow_le_pow_right₀ hu (show k ≤ k+1 by omega)
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 200000 + α⁻¹)
  have h5 := mul_le_mul_of_nonneg_left h2 ha
  have h6 := mul_le_mul_of_nonneg_left h3 hc
  rw [logPrice,pow_mul,← mul_pow]
  apply pow_le_pow_left₀
  · exact le_trans (by norm_num) (Base.one _)
  · simp only [size,abs_of_pos (inv_pos.mpr hα)]
    change 200000 + (A:ℝ) + α⁻¹ + widthLog N + _ ≤ _
    linarith

end PathPrinting.Balls
