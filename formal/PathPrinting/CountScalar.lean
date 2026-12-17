module

public import PathPrinting.Flow

@[expose] public section

noncomputable section
namespace PathPrinting.Flow

def lengthFactor (β : ℝ) : ℝ := 1 + 32 * (1 + β) / β

lemma lengthFactor_ge {β : ℝ} (hβ : 0 < β) : 33 ≤ lengthFactor β := by
  unfold lengthFactor
  have h : 0 ≤ 32 / β := div_nonneg (by norm_num) (le_of_lt hβ)
  have heq : 32 * (1 + β) / β = 32 / β + 32 := by
    field_simp
  linarith

theorem count_scalar {β ℓ r m T : ℝ} (hβ : 0 < β) (hr : 0 < r)
    (hm : β * r ≤ m)
    (ht : m + (ℓ - m) / lengthFactor β ≤ T)
    (henergy : T^2 ≤ r * (T + 32 * T^2 / ℓ)) :
    ℓ ≤ lengthFactor β * r := by
  let C := lengthFactor β
  have hC : 33 ≤ C := lengthFactor_ge hβ
  have hCpos : 0 < C := by linarith
  have hCβ : β * (C - 1) = 32 * (1 + β) := by
    dsimp [C, lengthFactor]
    field_simp
    ring
  have hCβ' : β * (C - 32) = β + 32 := by nlinarith [hCβ]
  by_contra hn
  have hl : C * r < ℓ := lt_of_not_ge hn
  have hlpos : 0 < ℓ := lt_trans (mul_pos hCpos hr) hl
  have hmpos : 0 < m := lt_of_lt_of_le (mul_pos hβ hr) hm
  have ht' : m + (ℓ - m) / C ≤ T := ht
  have hT : C * r + m * (C - 1) < C * T := by
    have ht'' : (ℓ - m) / C ≤ T - m := by linarith
    have := (div_le_iff₀ hCpos).mp ht''
    nlinarith
  have hT' : C * r + β * r * (C - 1) < C * T := by
    have := mul_nonneg (sub_nonneg.mpr (le_trans (by norm_num : (1 : ℝ) ≤ 33) hC))
      (sub_nonneg.mpr hm)
    nlinarith
  have hTpos : 0 < T := by nlinarith [mul_pos (sub_pos.mpr (by linarith : 1 < C)) hmpos]
  have hTr : r < T := by
    have := mul_pos hmpos (show 0 < C - 1 by linarith)
    nlinarith
  have he : (C - 32) * T ≤ C * r := by
    have he' := mul_le_mul_of_nonneg_right henergy (le_of_lt hlpos)
    have he'' : ℓ * T^2 ≤ r * T * ℓ + 32 * r * T^2 := by
      have hℓ : ℓ ≠ 0 := ne_of_gt hlpos
      field_simp at he'
      nlinarith
    have he''' : (ℓ - 32 * r) * T ≤ r * ℓ := by
      nlinarith [mul_pos hTpos (show 0 < T by assumption)]
    have hx := mul_nonneg (sub_nonneg.mpr (le_of_lt hl)) (sub_nonneg.mpr (le_of_lt hTr))
    have hy : r * ((C - 32) * T - C * r) ≤ 0 := by nlinarith
    nlinarith
  have hfactor : C * C ≤ (C - 32) * (C + β * (C - 1)) := by
    nlinarith [hCβ, hCβ', mul_nonneg (le_of_lt hβ) (by norm_num : (0 : ℝ) ≤ 32)]
  have hmul := mul_lt_mul_of_pos_left hT' (show 0 < C - 32 by linarith)
  have hmul' := mul_le_mul_of_nonneg_left he (le_of_lt hCpos)
  have hf := mul_le_mul_of_nonneg_right hfactor (le_of_lt hr)
  nlinarith

theorem gap_factor {β ℓ m g ℓ' m' T' : ℝ} (hβ : 0 < β)
    (hl : ℓ = g + 1 + ℓ') (hm : m = 1 + m') (r : ℝ)
    (hg : g ≤ lengthFactor β * r)
    (ht : m' + (ℓ' - m') / lengthFactor β ≤ T') :
    m + (ℓ - m) / lengthFactor β ≤ r + 1 + T' := by
  have hC : 0 < lengthFactor β := by
    have := lengthFactor_ge hβ
    linarith
  have hg' : g / lengthFactor β ≤ r := (div_le_iff₀ hC).2 (by nlinarith [hg])
  rw [hl, hm]
  have heq : (g + 1 + ℓ' - (1 + m')) / lengthFactor β =
      g / lengthFactor β + (ℓ' - m') / lengthFactor β := by
    ring
  rw [heq]
  linarith
