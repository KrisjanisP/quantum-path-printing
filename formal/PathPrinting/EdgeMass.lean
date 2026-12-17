module

public import PathPrinting.EdgeLaw
public import PathPrinting.Voltage

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open scoped BigOperators

theorem prefactor {d H R γ : ℝ} (hd : 0 < d) (hg : 0 < γ)
    (hl : d ≤ H) (hu : H ≤ 16*d/γ) (hr0 : 0 ≤ R) (hr : R ≤ d) :
    γ/(64*d) ≤ H/(H+R)^2 ∧ H/(H+R)^2 ≤ 1/d := by
  have hH : 0 < H := lt_of_lt_of_le hd hl
  have hs : 0 < H + R := by linarith
  have hs2 : 0 < (H+R)^2 := sq_pos_of_pos hs
  have h4 : (H+R)^2 ≤ 4*H^2 := by nlinarith
  have hlow : 1/(4*H) ≤ H/(H+R)^2 := by
    apply (div_le_div_iff₀ (by positivity : 0 < 4*H) hs2).2
    nlinarith
  have hh : H*γ ≤ 16*d := (le_div_iff₀ hg).1 hu
  constructor
  · apply le_trans ?_ hlow
    apply (div_le_div_iff₀ (by positivity : 0 < 64*d) (by positivity : 0 < 4*H)).2
    nlinarith
  · apply (div_le_div_iff₀ hs2 hd).2
    nlinarith [sq_nonneg R]

theorem edge_mass {V E : Type} [Fintype V] [Fintype E]
    {N : Flow.Net V E} {x y : V} {F : E → ℝ} (hf : Flow.Electric N x y F)
    {d H μ γ : ℝ} (hd : 0 < d) (hg : 0 < γ) (hl : d ≤ H)
    (hu : H ≤ 16*d/γ) (hr : Flow.energy F ≤ d)
    (M B : Finset E) (hm : μ*d ≤ M.card)
    (hi : ∀ e ∈ M, 1/2 ≤ |F e|)
    (hb : (B.card:ℝ) ≤ 2*(μ*γ/16384/1024)*d) :
    μ*γ/256 ≤ Slots.edgeLaw H F (some '' (↑M : Set E)) ∧
    Slots.edgeLaw H F (some '' (↑B : Set E)) ≤ 2*(μ*γ/16384/1024) := by
  classical
  have hp := prefactor hd hg hl hu (Flow.energy_nonneg F) hr
  have hsM : (M.card : ℝ)/4 ≤ ∑ e ∈ M, (F e)^2 := by
    calc
      (M.card : ℝ)/4 = ∑ _e ∈ M, (1/4 : ℝ) := by simp; ring
      _ ≤ ∑ e ∈ M, (F e)^2 := by
        apply Finset.sum_le_sum
        intro e he
        have h := hi e he
        nlinarith [sq_abs (F e)]
  have hsB : (∑ e ∈ B, (F e)^2) ≤ B.card := by
    calc
      (∑ e ∈ B, (F e)^2) ≤ ∑ _e ∈ B, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro e he
        have h := Flow.electric_current_abs_le_one hf e
        have hn := abs_nonneg (F e)
        nlinarith [sq_abs (F e)]
      _ = B.card := by simp
  have hsum : 0 ≤ ∑ e ∈ M, (F e)^2 :=
    Finset.sum_nonneg fun e _ => sq_nonneg (F e)
  have hsumB : 0 ≤ ∑ e ∈ B, (F e)^2 :=
    Finset.sum_nonneg fun e _ => sq_nonneg (F e)
  rw [Slots.edgeLaw_finset, Slots.edgeLaw_finset]
  constructor
  · have h1 := mul_le_mul_of_nonneg_right hp.1 hsum
    have h2 := mul_le_mul_of_nonneg_left (le_trans (div_le_div_of_nonneg_right hm (by norm_num)) hsM)
      (show 0 ≤ γ/(64*d) by positivity)
    have heq : γ / (64*d) * (μ*d/4) = μ*γ/256 := by
      field_simp
      ring
    linarith
  · have h1 := mul_le_mul_of_nonneg_right hp.2 hsumB
    have h2 := mul_le_mul_of_nonneg_left hsB (show 0 ≤ (1:ℝ)/d by positivity)
    have h3 : (1:ℝ)/d * (B.card : ℝ) ≤ 2*(μ*γ/16384/1024) := by
      rw [one_div, ← div_eq_inv_mul]
      exact (div_le_iff₀ hd).2 hb
    linarith

end PathPrinting.Electrical
