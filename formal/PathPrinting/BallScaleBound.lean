module

public import PathPrinting.BallMajorant
public import PathPrinting.BallPlans

@[expose] public section
noncomputable section
namespace PathPrinting.Balls

private theorem cost_inv_min {X : Base} {x y : ℝ} {k : ℕ}
    (hx : X.Cost x⁻¹ k) (hy : X.Cost y⁻¹ k) :
    X.Cost (min x y)⁻¹ k := by
  by_cases h : x ≤ y
  · simpa [min_eq_left h] using hx
  · simpa [min_eq_right (le_of_not_ge h)] using hy

theorem Base.margin_bound {X : Base} {α γ : ℝ} (ha : 0 < α) (hg : 0 < γ)
    (ha' : X.Cost α⁻¹ 1) (hg' : X.Cost γ⁻¹ 6) :
    X.Cost (marginSize α γ)⁻¹ 32 := by
  have hg2 : X.Cost ((γ⁻¹)^2) 12 := by
    simpa using hg'.pow 2
  have h1 : X.Cost (100 : ℝ) 32 := (X.const (by norm_num) (by norm_num)).raise (by norm_num)
  have h2 : X.Cost (163840 * (γ⁻¹)^2) 32 :=
    ((X.const (by norm_num) (by norm_num)).mul hg2).raise (by norm_num)
  have h3 : X.Cost (50000 * α⁻¹ * γ⁻¹) 32 :=
    (((X.const (by norm_num) (by norm_num)).mul ha').mul hg').raise (by norm_num)
  have h4 : X.Cost (50000 * (γ⁻¹)^2) 32 :=
    ((X.const (by norm_num) (by norm_num)).mul hg2).raise (by norm_num)
  have h5 : X.Cost ((80000 * (γ⁻¹)^2)^2) 32 := by
    exact (((X.const (by norm_num) (by norm_num)).mul hg2).pow 2).raise (by norm_num)
  have hnα : α ≠ 0 := ne_of_gt ha
  have hnγ : γ ≠ 0 := ne_of_gt hg
  apply cost_inv_min
  · apply cost_inv_min
    · apply cost_inv_min
      · apply cost_inv_min
        · norm_num
          exact h1
        · convert h2 using 1; dsimp [fraction]; field_simp; ring
      · convert h3 using 1; field_simp; ring
    · convert h4 using 1; field_simp; ring
  · convert h5 using 1; field_simp

end PathPrinting.Balls
