module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace PathPrinting.Locality

theorem profile_scale {U σ γ : ℝ} (hU : 1 ≤ U) (hσ : 0 < σ)
    (hσ' : σ ≤ 1) (hγ : 0 < γ) (hγ' : γ ≤ 1) :
    ∃ B M : ℕ, 0 < B ∧ 0 < M ∧ 4 ≤ γ * B ∧ 64*U ≤ σ*γ*M ∧
      (2:ℝ)*(4*(B:ℝ)*M + 1) ≤ 2602*U/(σ*γ^2) := by
  let B := Nat.ceil (4/γ)
  let M := Nat.ceil (64*U/(σ*γ))
  have hsg : 0 < σ * γ := mul_pos hσ hγ
  have hb₀ : 4/γ ≤ (B : ℝ) := Nat.le_ceil _
  have hm₀ : 64*U/(σ*γ) ≤ (M : ℝ) := Nat.le_ceil _
  have hb₁ : (B : ℝ) < 4/γ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm₁ : (M : ℝ) < 64*U/(σ*γ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hbpos : 0 < B := by
    have : 0 < (B : ℝ) := lt_of_lt_of_le (by positivity) hb₀
    exact_mod_cast this
  have hmpos : 0 < M := by
    have : 0 < (M : ℝ) := lt_of_lt_of_le (by positivity) hm₀
    exact_mod_cast this
  have hbmin : 4 ≤ γ * B := (div_le_iff₀ hγ).mp hb₀ |>.trans_eq (by ring)
  have hmmin : 64*U ≤ σ*γ*M := by
    simpa [mul_comm] using (div_le_iff₀ hsg).mp hm₀
  have hbmax : γ * B ≤ 5 := by
    have hmul := mul_lt_mul_of_pos_left hb₁ hγ
    have hid : γ * (4/γ + 1) = 4 + γ := by field_simp
    rw [hid] at hmul
    linarith
  have hmmax : σ*γ*M ≤ 65*U := by
    have hmul := mul_lt_mul_of_pos_left hm₁ hsg
    have hid : (σ*γ) * (64*U/(σ*γ) + 1) = 64*U + σ*γ := by field_simp
    rw [hid] at hmul
    have hsγ : σ*γ ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hσ') (sub_nonneg.mpr hγ')]
    nlinarith
  have hproduct : (γ * B) * (σ*γ*M) ≤ 5 * (65*U) :=
    mul_le_mul hbmax hmmax (by positivity) (by norm_num)
  have hsmall : σ*γ^2 ≤ U := by
    have hsγ : σ*γ ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hσ') (sub_nonneg.mpr hγ')]
    have hp := mul_le_mul_of_nonneg_left hγ' (show 0 ≤ σ*γ by positivity)
    nlinarith
  refine ⟨B, M, hbpos, hmpos, hbmin, hmmin, ?_⟩
  apply (le_div_iff₀ (by positivity : 0 < σ*γ^2)).2
  nlinarith [hproduct]

theorem profile_energy {U σ γ : ℝ} {M l : ℕ} (hU : 1 ≤ U)
    (hγ : 0 < γ) (hM : 0 < M) (hl : 0 < l)
    (h : 64*U ≤ σ*γ*M) :
    16/(γ*((M*l:ℕ):ℝ)) ≤ σ/(4*(U*l)) := by
  have hMr : 0 < (M : ℝ) := by exact_mod_cast hM
  have hlr : 0 < (l : ℝ) := by exact_mod_cast hl
  have hUr : 0 < U := by linarith
  apply (div_le_div_iff₀ (by positivity : 0 < γ*((M*l:ℕ):ℝ))
    (by positivity : 0 < 4*(U*l))).2
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (le_of_lt hlr)]

end PathPrinting.Locality
