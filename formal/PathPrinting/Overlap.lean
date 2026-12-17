module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PathPrinting.Adversary

open scoped BigOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

open Classical in
/-- One oracle call changes overlap only at differing answers. -/
lemma query_overlap {I A : Type*} [Fintype I] (O : A → H →ₗᵢ[ℂ] H)
    (X Y : I → A) (ψ φ : I → H) :
    ‖(∑ i, inner ℂ (O (X i) (ψ i)) (O (Y i) (φ i))) -
      ∑ i, inner ℂ (ψ i) (φ i)‖ ≤
      2 * ∑ i ∈ Finset.univ.filter (fun i => X i ≠ Y i),
        Real.sqrt ((‖ψ i‖^2)*(‖φ i‖^2)) := by
  classical
  let d : I → ℂ := fun i => inner ℂ (O (X i) (ψ i)) (O (Y i) (φ i)) - inner ℂ (ψ i) (φ i)
  have heq : ∑ i, d i = ∑ i ∈ Finset.univ.filter (fun i => X i ≠ Y i), d i := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    have h : X i = Y i := by simpa using hi
    simp [d, h, LinearIsometry.inner_map_map]
  rw [← Finset.sum_sub_distrib]
  change ‖∑ i, d i‖ ≤ _
  rw [heq]
  calc
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i => X i ≠ Y i), ‖d i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i => X i ≠ Y i),
        2 * Real.sqrt ((‖ψ i‖^2)*(‖φ i‖^2)) := by
      apply Finset.sum_le_sum
      intro i hi
      have h₁ := norm_inner_le_norm (𝕜 := ℂ) (O (X i) (ψ i)) (O (Y i) (φ i))
      have h₂ := norm_inner_le_norm (𝕜 := ℂ) (ψ i) (φ i)
      simp only [LinearIsometry.norm_map] at h₁
      have hs : Real.sqrt ((‖ψ i‖^2)*(‖φ i‖^2)) = ‖ψ i‖*‖φ i‖ := by
        rw [← mul_pow, Real.sqrt_sq_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      rw [hs]
      have ht := norm_sub_le (inner ℂ (O (X i) (ψ i)) (O (Y i) (φ i))) (inner ℂ (ψ i) (φ i))
      dsimp [d]
      linarith
    _ = _ := by rw [Finset.mul_sum]

/-- Cauchy-Schwarz for a finite nonnegative joint weighting (not necessarily normalized). -/
lemma weighted_sqrt_cauchy {I : Type*} (s : Finset I) (w p q : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    (∑ i ∈ s, w i * Real.sqrt (p i*q i)) ≤
      Real.sqrt ((∑ i ∈ s, w i*p i) * (∑ i ∈ s, w i*q i)) := by
  apply Real.le_sqrt_of_sq_le
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (fun i _ => mul_nonneg (hw i) (hp i)) (fun i _ => mul_nonneg (hw i) (hq i))
  intro i hi
  have hs := Real.sq_sqrt (mul_nonneg (hp i) (hq i))
  nlinarith [sq_nonneg (w i)]

/-- The selected address may depend on the pair, with arbitrary finite joint weights. -/
lemma paired_address_cauchy {X Y I : Type*} [Fintype X] [Fintype Y]
    (w : X × Y → ℝ) (address : X × Y → I)
    (px : X → I → ℝ) (py : Y → I → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hp : ∀ x i, 0 ≤ px x i) (hq : ∀ y i, 0 ≤ py y i) :
    (∑ z, w z * Real.sqrt (px z.1 (address z) * py z.2 (address z))) ≤
      Real.sqrt ((∑ z, w z * px z.1 (address z)) *
                 (∑ z, w z * py z.2 (address z))) := by
  exact weighted_sqrt_cauchy Finset.univ w
    (fun z => px z.1 (address z)) (fun z => py z.2 (address z))
    hw (fun z => hp z.1 (address z)) (fun z => hq z.2 (address z))

/-- The two-outcome numerical estimate for unit states. -/
lemma binary_overlap_numeric (a b c d : ℝ)
    (hψ : a^2+b^2=1) (hφ : c^2+d^2=1)
    (hp : (2:ℝ)/3 ≤ a^2) (hq : c^2 ≤ (1:ℝ)/3) :
    a*c+b*d ≤ 2*Real.sqrt 2/3 := by
  let t := Real.sqrt 2
  have ht0 : 0 < t := by dsimp [t]; positivity
  have ht : t^2 = 2 := by dsimp [t]; norm_num
  have htc : (t*c)^2 = 2*c^2 := by rw [mul_pow, ht]
  have htb : (t*b)^2 = 2*b^2 := by rw [mul_pow, ht]
  have h1 : 2*t*a*c ≤ a^2+2*c^2 := by nlinarith [sq_nonneg (a-t*c)]
  have h2 : 2*t*b*d ≤ 2*b^2+d^2 := by nlinarith [sq_nonneg (t*b-d)]
  have hsum : 2*t*(a*c+b*d) ≤ (8:ℝ)/3 := by nlinarith
  have hh : 2*t*(2*t/3) = (8:ℝ)/3 := by nlinarith [ht]
  have hmul : 2*t*(a*c+b*d) ≤ 2*t*(2*t/3) := by linarith
  exact (le_of_mul_le_mul_left hmul (by positivity) : _)

/-- The success and failure components represent an orthogonal two-outcome measurement. -/
lemma binary_measurement_overlap (ψ₁ ψ₀ φ₁ φ₀ : H)
    (hψ : ‖ψ₁‖^2 + ‖ψ₀‖^2 = 1) (hφ : ‖φ₁‖^2 + ‖φ₀‖^2 = 1)
    (hp : (2:ℝ)/3 ≤ ‖ψ₁‖^2) (hq : ‖φ₁‖^2 ≤ (1:ℝ)/3) :
    (inner ℂ ψ₁ φ₁ + inner ℂ ψ₀ φ₀).re ≤ 2*Real.sqrt 2/3 := by
  have h₁ := (Complex.re_le_norm (inner ℂ ψ₁ φ₁)).trans (norm_inner_le_norm (𝕜 := ℂ) ψ₁ φ₁)
  have h₀ := (Complex.re_le_norm (inner ℂ ψ₀ φ₀)).trans (norm_inner_le_norm (𝕜 := ℂ) ψ₀ φ₀)
  have h := binary_overlap_numeric ‖ψ₁‖ ‖ψ₀‖ ‖φ₁‖ ‖φ₀‖
    hψ hφ hp hq
  simp only [Complex.add_re]
  linarith

end PathPrinting.Adversary
