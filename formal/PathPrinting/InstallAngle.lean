module

public import PathPrinting.BudgetScale

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Ten

theorem ordinary_precision {N γ : ℝ} (hN : 16 ≤ N) (hg : 0 < γ)
    (hg' : 4096/γ ≤ N) :
    let θ := theta N (1/256) 1
    θ ≤ 1/N^10 ∧ 4*Real.sqrt θ+θ/8 ≤ 1/N^10 ∧
      θ ≤ γ*(1/N^32)/4096 := by
  have hn : 0 < N := by linarith
  have hn1 : 1 ≤ N := by linarith
  have hp (a b : ℕ) (hab : a ≤ b) : N^a ≤ N^b :=
    pow_le_pow_right₀ hn1 hab
  have ht : theta N (1/256) 1 = 1/(256*N^80) := by
    simp [theta]
    ring
  have hs : Real.sqrt (theta N (1/256) 1) = 1/(16*N^40) := by
    rw [ht]
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    field_simp
    ring
  have h80 : 0 < N^80 := by positivity
  have h40 : 0 < N^40 := by positivity
  have h10 : 0 < N^10 := by positivity
  have h32 : 0 < N^32 := by positivity
  have h33 : 0 < N^33 := by positivity
  have h8010 := hp 10 80 (by omega)
  have h4010 := hp 10 40 (by omega)
  have h8033 := hp 33 80 (by omega)
  have hgN : 4096 ≤ γ*N := by
    have := (div_le_iff₀ hg).mp hg'
    nlinarith
  dsimp only
  rw [hs, ht]
  constructor
  · apply (div_le_div_iff₀ (by positivity) h10).2
    nlinarith
  constructor
  · have h₁ : 1/(16*N^40) ≤ 1/(16*N^10) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith
    have h₂ : 1/(256*N^80) ≤ 1/N^10 := by
      apply (div_le_div_iff₀ (by positivity) h10).2
      nlinarith
    have h₃ : 0 ≤ 1/N^10 := by positivity
    have h₄ : 1/(16*N^10) = (1/N^10)/16 := by ring
    rw [h₄] at h₁
    nlinarith
  · have h₁ : 1/(256*N^80) ≤ 1/N^33 := by
      apply (div_le_div_iff₀ (by positivity) h33).2
      nlinarith
    have h₂ : 1/N^33 ≤ γ*(1/N^32)/4096 := by
      rw [show N^33 = N^32*N by ring]
      apply (div_le_iff₀ (mul_pos h32 hn)).2
      field_simp
      nlinarith
    exact h₁.trans h₂

theorem count_slack {N q : ℝ} (hN : 16 ≤ N) (hq : 0 < q)
    (hq' : 1/q ≤ N) (ha : 1000/(2*(q/16)^2) ≤ N) :
    1 ≤ q*N^6 ∧ 1000*N^3 ≤ 2*N^6*(q/16)^2 ∧
      4*N^2*N^6 ≤ N^14 := by
  have hn : 0 < N := by linarith
  have hn1 : 1 ≤ N := by linarith
  have hp (a b : ℕ) (hab : a ≤ b) : N^a ≤ N^b :=
    pow_le_pow_right₀ hn1 hab
  have hqN : 1 ≤ q*N := by simpa [mul_comm] using (div_le_iff₀ hq).mp hq'
  have haN : 1000 ≤ N*(2*(q/16)^2) :=
    (div_le_iff₀ (by positivity)).mp ha
  have h16 : 16 ≤ N^6 := by
    have h : N ≤ N^6 := by simpa using hp 1 6 (by omega)
    exact hN.trans h
  have h46 := hp 4 6 (by omega)
  have h814 := hp 8 14 (by omega)
  constructor
  · have h : N ≤ N^6 := by simpa using hp 1 6 (by omega)
    exact hqN.trans (mul_le_mul_of_nonneg_left h hq.le)
  constructor
  · have h := mul_le_mul_of_nonneg_right haN (show 0 ≤ N^3 by positivity)
    have h' := mul_le_mul_of_nonneg_left h46 (show 0 ≤ 2*(q/16)^2 by positivity)
    have heq : N * (2*(q/16)^2) * N^3 = 2*(q/16)^2*N^4 := by ring
    rw [heq] at h
    nlinarith
  · have h := mul_le_mul_of_nonneg_left h16 (show 0 ≤ N^8 by positivity)
    have h8 : 0 ≤ N^8 := by positivity
    nlinarith [show N^2*N^6 = N^8 by ring]

end PathPrinting.Electrical.Ten

