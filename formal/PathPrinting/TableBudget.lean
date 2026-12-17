module

public import PathPrinting.BallTuning

@[expose] public section
noncomputable section
namespace PathPrinting.Balls

def depthFactor (A : ℕ) (α : ℝ) : ℕ :=
  ⌈(α^4/(4096*20000^2*(A:ℝ)^6)/2)⁻¹⌉₊

theorem maxDepth_log (A N : ℕ) (α : ℝ) :
    maxDepth A α N ≤ depthFactor A α * widthLog N := by
  have hp : (N:ℝ)+1 ≤ (2:ℝ)^widthLog N := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (N+1)
  have hl := Real.log_le_log (by positivity : 0 < (N:ℝ)+1) hp
  rw [Real.log_pow] at hl
  have h2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hlog : Real.log ((N:ℝ)+1) ≤ widthLog N :=
    hl.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) h2)
  have hi : 0 ≤ (α^4/(4096*20000^2*(A:ℝ)^6)/2)⁻¹ := by positivity
  have hf : (α^4/(4096*20000^2*(A:ℝ)^6)/2)⁻¹ ≤
      (depthFactor A α : ℝ) := Nat.le_ceil _
  apply Nat.ceil_le.mpr
  change -Real.log (1/((N:ℝ)+1)) /
    (α^4/(4096*20000^2*(A:ℝ)^6)/2) ≤ _
  rw [one_div, Real.log_inv, neg_neg, div_eq_mul_inv, Nat.cast_mul,
    mul_comm (depthFactor A α : ℝ)]
  exact mul_le_mul hlog hf hi (Nat.cast_nonneg _)

theorem Settings.depth_log {P : Settings} {A b : ℕ} {α : ℝ}
    (hb : 1 ≤ b) (hA : b ≤ A) (ha : 0 < α) (ha' : α ≤ 1)
    (hg : threshold b A α < 2*P.γ) (N : ℕ) :
    P.heightCap N ≤ depthFactor A α * widthLog N := by
  exact (depth_le hb hA ha ha' hg N).trans (maxDepth_log A N α)

end PathPrinting.Balls
