module

public import PathPrinting.Reflection

@[expose] public section
noncomputable section
namespace PathPrinting.Reflection
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The residual of a minimum over the range of Q is orthogonal to that range. -/
theorem residual_orthogonal (P Q : Projector H) (w r : H)
    (hw : P.map w = w) (hr : Q.map r = r)
    (hmin : ∀ s, Q.map s = s → objective P w r 0 ≤ objective P w s 0) :
    ∀ v, Q.map v = v → ⟪w - (2 : ℝ) • P.map r, v⟫ = 0 := by
  intro v hv
  let d := w - (2 : ℝ) • P.map r
  have hd : P.map d = d := by
    simp [d, hw, P.idem]
  have hpair : ⟪d, P.map v⟫ = ⟪d, v⟫ := by
    rw [← P.symmetric, hd]
  have hquad (t : ℝ) : 0 ≤ -4*t*⟪d,v⟫ + 4*t^2*‖P.map v‖^2 := by
    have hfixed : Q.map (r + t • v) = r + t • v := by
      simp [hr, hv]
    have h := hmin (r + t • v) hfixed
    have he : w - (2 : ℝ) • P.map (r + t • v) = d - (2*t) • P.map v := by
      simp only [map_add, map_smul, d]
      module
    simp only [objective, zero_mul, add_zero, he] at h
    change ‖d‖^2 ≤ ‖d - (2*t) • P.map v‖^2 at h
    conv at h =>
      rhs
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, hpair]
    nlinarith
  let a : ℝ := ⟪d,v⟫
  let b : ℝ := ‖P.map v‖^2
  have hb : 0 ≤ b := sq_nonneg _
  by_cases hb0 : b = 0
  · have hp : P.map v = 0 := by
      have : ‖P.map v‖ = 0 := by dsimp [b] at hb0; nlinarith [norm_nonneg (P.map v)]
      exact norm_eq_zero.mp this
    rw [hp, inner_zero_right] at hpair
    exact hpair.symm
  · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have h := hquad (a/(2*b))
    change 0 ≤ -4*(a/(2*b))*a + 4*(a/(2*b))^2*b at h
    have h' : 0 ≤ -a^2 / b := by
      convert h using 1
      field_simp
      ring
    have : a^2 ≤ 0 := by
      have hm := mul_nonneg h' (le_of_lt hbpos)
      field_simp at hm
      linarith
    have : a = 0 := by nlinarith [sq_nonneg a]
    exact this

/-- Exact squared distance from the resolvent vector to the unpenalized
minimum residual, without a spectral decomposition. -/
theorem residual_distance (P Q : Projector H) (w y r : H) (z : ℝ)
    (hz : 0 < z) (hz1 : z < 1) (hw : P.map w = w)
    (hy : y = (1-z) • w + z • walk P Q y)
    (hr : Q.map r = r)
    (hmin : ∀ s, Q.map s = s → objective P w r 0 ≤ objective P w s 0) :
    ‖y - (w - (2 : ℝ) • P.map r)‖^2 = ‖y‖^2 - objective P w r 0 := by
  let d := w - (2 : ℝ) • P.map r
  have hd : P.map d = d := by simp [d, hw, P.idem]
  have hortho := residual_orthogonal P Q w r hw hr hmin
  have hq : ⟪d, Q.map y⟫ = 0 := hortho (Q.map y) (Q.idem y)
  have hr0 : ⟪d, r⟫ = 0 := hortho r hr
  have hpq := P.symmetric d (Q.map y)
  have hpy := P.symmetric d y
  have hpr := P.symmetric d r
  rw [hd] at hpq hpy hpr
  have hdw : ⟪d,w⟫ = ‖d‖^2 := by
    have hi := congrArg (fun t : H => ⟪d,t⟫)
      (show d = w - (2 : ℝ) • P.map r from rfl)
    simp only [inner_sub_right, real_inner_smul_right] at hi
    rw [real_inner_self_eq_norm_sq] at hi
    linarith
  have hyinner := congrArg (fun t : H => ⟪d,t⟫) hy
  simp only [walk, reflect, map_sub, map_smul, inner_add_right, inner_sub_right,
    real_inner_smul_right] at hyinner
  have hdy : ⟪d,y⟫ = ‖d‖^2 := by nlinarith
  change ‖y-d‖^2 = ‖y‖^2 - objective P w r 0
  rw [norm_sub_sq_real]
  simp only [objective, zero_mul, add_zero]
  change ‖y‖^2 - 2*⟪y,d⟫ + ‖d‖^2 = ‖y‖^2 - ‖d‖^2
  nlinarith [real_inner_comm y d]
