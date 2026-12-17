module

public import PathPrinting.BudgetSize
public import PathPrinting.BudgetDepth

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Ten

theorem logs {n : ℕ} (hn : 0 < n) :
    Nat.clog 2 (n+1) ≤ Nat.clog 2 (2*n) ∧ Nat.clog 2 (2*n) ≤ size n ∧
    Real.log n ≤ (size n:ℝ) ∧ Real.log ((n:ℝ)+1) ≤ (size n:ℝ) := by
  have h₁ : Nat.clog 2 (n+1) ≤ Nat.clog 2 (2*n) :=
    Nat.clog_mono_right 2 (by omega)
  have h₂ : Nat.clog 2 (2*n) ≤ size n := by
    exact Nat.le_pow_clog (by decide) _
  have hp : n+1 ≤ 2 ^ Nat.clog 2 (n+1) := Nat.le_pow_clog (by decide) _
  have hp' : (n:ℝ)+1 ≤ (2:ℝ) ^ Nat.clog 2 (n+1) := by exact_mod_cast hp
  have hl2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hl : Real.log ((n:ℝ)+1) ≤ (size n:ℝ) := by
    have hlog := Real.log_le_log (show (0:ℝ) < (n:ℝ)+1 by positivity) hp'
    rw [Real.log_pow] at hlog
    have hc : (Nat.clog 2 (n+1):ℝ) ≤ size n := by exact_mod_cast h₁.trans h₂
    have hc0 : (0:ℝ) ≤ Nat.clog 2 (n+1) := Nat.cast_nonneg _
    nlinarith
  refine ⟨h₁, h₂, ?_, hl⟩
  exact (Real.log_le_log (by exact_mod_cast hn) (by linarith)).trans hl

theorem level_count {R : Rules} {n : ℕ} {N : ℝ} (hn : 2 ≤ N)
    (hl : (Nat.clog 2 (n+1):ℝ) ≤ N) (hρ : 0 < margin R.q R.γ)
    (hm : 2/(margin R.q R.γ) ≤ N) : (Prefix.levels R n:ℝ) ≤ N^2 := by
  have hc := Nat.ceil_lt_add_one (show 0 ≤ 1 / margin R.q R.γ by positivity)
  have hm' : 1 / margin R.q R.γ ≤ N / 2 := by
    rw [div_eq_mul_inv] at hm ⊢
    linarith
  have hceil : (⌈1 / margin R.q R.γ⌉₊ : ℝ) ≤ N := by linarith
  rw [Prefix.levels, Nat.cast_mul, pow_two]
  exact mul_le_mul hceil hl (Nat.cast_nonneg _) (by linarith)

theorem eventually_large (Z : ℝ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n ∧ Z ≤ (size n:ℝ) := by
  obtain ⟨m, hm⟩ := exists_nat_gt Z
  refine ⟨2^m, ?_⟩
  intro n hn
  have hp : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hlog : m ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have hs := (size_spec hp).1
  have hcast : (m:ℝ) ≤ size n := by exact_mod_cast (show m ≤ size n by omega)
  exact ⟨hp, le_trans (le_of_lt hm) hcast⟩

end PathPrinting.Electrical.Ten
