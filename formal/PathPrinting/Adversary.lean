module

public import PathPrinting.Overlap

@[expose] public section

namespace PathPrinting.Adversary

open scoped BigOperators

variable {Ω I A H : Type*} [Fintype Ω] [Fintype I]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def preOverlap (ψ φ : ℕ → Ω → I → H) (t : ℕ) (ω : Ω) : ℂ :=
  ∑ i, inner ℂ (ψ t ω i) (φ t ω i)

def postOverlap (O : A → H →ₗᵢ[ℂ] H) (X Y : Ω → I → A)
    (ψ φ : ℕ → Ω → I → H) (t : ℕ) (ω : Ω) : ℂ :=
  ∑ i, inner ℂ (O (X ω i) (ψ t ω i)) (O (Y ω i) (φ t ω i))

open Classical in
noncomputable def queryCost (X Y : Ω → I → A) (ψ φ : ℕ → Ω → I → H) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i => X ω i ≠ Y ω i),
    Real.sqrt (‖ψ t ω i‖^2 * ‖φ t ω i‖^2)

def meanPre (w : Ω → ℝ) (ψ φ : ℕ → Ω → I → H) (t : ℕ) : ℝ :=
  ∑ ω, w ω * (preOverlap ψ φ t ω).re

noncomputable def meanCost (w : Ω → ℝ) (X Y : Ω → I → A)
    (ψ φ : ℕ → Ω → I → H) (t : ℕ) : ℝ :=
  ∑ ω, w ω * queryCost X Y ψ φ t ω

lemma mean_step (w : Ω → ℝ) (O : A → H →ₗᵢ[ℂ] H) (X Y : Ω → I → A)
    (ψ φ : ℕ → Ω → I → H) (t : ℕ) (hw : ∀ ω, 0 ≤ w ω)
    (hcont : ∀ ω, preOverlap ψ φ (t+1) ω = postOverlap O X Y ψ φ t ω) :
    meanPre w ψ φ t - meanPre w ψ φ (t+1) ≤ 2 * meanCost w X Y ψ φ t := by
  have h : ∀ ω, (preOverlap ψ φ t ω).re - (preOverlap ψ φ (t+1) ω).re ≤
      2 * queryCost X Y ψ φ t ω := by
    intro ω
    have hb := query_overlap O (X ω) (Y ω) (ψ t ω) (φ t ω)
    change ‖postOverlap O X Y ψ φ t ω - preOverlap ψ φ t ω‖ ≤ _ at hb
    have hh := Complex.re_le_norm (preOverlap ψ φ t ω - postOverlap O X Y ψ φ t ω)
    rw [norm_sub_rev] at hh
    rw [hcont ω, ← Complex.sub_re]
    exact le_trans hh hb
  unfold meanPre meanCost
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro ω hω
  have hh := mul_le_mul_of_nonneg_left (h ω) (hw ω)
  nlinarith

/-- Fixed-budget distributional adversary inequality, with query cost proved above. -/
lemma fixed_budget {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℂ J]
    (w : Ω → ℝ) (O : A → H →ₗᵢ[ℂ] H) (X Y : Ω → I → A)
    (ψ φ : ℕ → Ω → I → H) (T : ℕ) (B : ℝ)
    (ψ₁ ψ₀ φ₁ φ₀ : Ω → J)
    (hw : ∀ ω, 0 ≤ w ω) (hweight : ∑ ω, w ω = 1)
    (hstart : ∀ ω, (preOverlap ψ φ 0 ω).re = 1)
    (hcont : ∀ t < T, ∀ ω, preOverlap ψ φ (t+1) ω = postOverlap O X Y ψ φ t ω)
    (hfinal : ∀ ω, preOverlap ψ φ T ω = inner ℂ (ψ₁ ω) (φ₁ ω) + inner ℂ (ψ₀ ω) (φ₀ ω))
    (hψ : ∀ ω, ‖ψ₁ ω‖^2 + ‖ψ₀ ω‖^2 = 1)
    (hφ : ∀ ω, ‖φ₁ ω‖^2 + ‖φ₀ ω‖^2 = 1)
    (hp : ∀ ω, (2:ℝ)/3 ≤ ‖ψ₁ ω‖^2)
    (hq : ∀ ω, ‖φ₁ ω‖^2 ≤ (1:ℝ)/3)
    (hcost : ∀ t < T, meanCost w X Y ψ φ t ≤ B) :
    1 - 2*Real.sqrt 2/3 ≤ 2*(T:ℝ)*B := by
  have hzero : meanPre w ψ φ 0 = 1 := by
    simp only [meanPre, hstart, mul_one, hweight]
  have hlast : meanPre w ψ φ T ≤ 2*Real.sqrt 2/3 := by
    calc
      meanPre w ψ φ T ≤ ∑ ω, w ω * (2*Real.sqrt 2/3) := by
        apply Finset.sum_le_sum
        intro ω hω
        rw [hfinal ω]
        exact mul_le_mul_of_nonneg_left
          (binary_measurement_overlap (ψ₁ ω) (ψ₀ ω) (φ₁ ω) (φ₀ ω)
            (hψ ω) (hφ ω) (hp ω) (hq ω)) (hw ω)
      _ = _ := by rw [← Finset.sum_mul, hweight]; ring
  have hsum : (∑ t ∈ Finset.range T, (meanPre w ψ φ t - meanPre w ψ φ (t+1))) ≤
      ∑ _t ∈ Finset.range T, 2*B := by
    apply Finset.sum_le_sum
    intro t ht
    have ht' : t < T := Finset.mem_range.mp ht
    exact (mean_step w O X Y ψ φ t hw (hcont t ht')).trans (by linarith [hcost t ht'])
  rw [Finset.sum_range_sub', hzero] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  linarith

omit [InnerProductSpace ℂ H] in
/-- A noninjective list of labels covers the changed-address set. -/
lemma covered_query_cost (w : Ω → ℝ) (X Y : Ω → I → A)
    (ψ φ : ℕ → Ω → I → H) (t m : ℕ) (address : Ω → Fin m → I) (C : ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hC : 0 ≤ C)
    (hcover : ∀ ω i, X ω i ≠ Y ω i → ∃ j, address ω j = i)
    (hprod : ∀ j : Fin m,
      (∑ ω, w ω * ‖ψ t ω (address ω j)‖^2) *
      (∑ ω, w ω * ‖φ t ω (address ω j)‖^2) ≤ C^2) :
    meanCost w X Y ψ φ t ≤ (m : ℝ)*C := by
  classical
  let r : Ω → I → ℝ := fun ω i => Real.sqrt (‖ψ t ω i‖^2 * ‖φ t ω i‖^2)
  have hpoint : ∀ ω, queryCost X Y ψ φ t ω ≤ ∑ j : Fin m, r ω (address ω j) := by
    intro ω
    have hsub : Finset.univ.filter (fun i => X ω i ≠ Y ω i) ⊆
        Finset.univ.image (address ω) := by
      intro i hi
      have hd := (Finset.mem_filter.mp hi).2
      obtain ⟨j, hj⟩ := hcover ω i hd
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
    change (∑ i ∈ Finset.univ.filter (fun i => X ω i ≠ Y ω i), r ω i) ≤ _
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (by
      intro i hi hn
      exact Real.sqrt_nonneg _)).trans
      (Finset.sum_image_le_of_nonneg (by intro i hi; exact Real.sqrt_nonneg _))
  have hlabel : ∀ j : Fin m, (∑ ω, w ω * r ω (address ω j)) ≤ C := by
    intro j
    have hc := weighted_sqrt_cauchy Finset.univ w
      (fun ω => ‖ψ t ω (address ω j)‖^2)
      (fun ω => ‖φ t ω (address ω j)‖^2)
      hw (fun ω => sq_nonneg _) (fun ω => sq_nonneg _)
    exact hc.trans ((Real.sqrt_le_left hC).2 (hprod j))
  calc
    meanCost w X Y ψ φ t ≤ ∑ ω, w ω * ∑ j : Fin m, r ω (address ω j) := by
      unfold meanCost
      exact Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (hpoint ω) (hw ω))
    _ = ∑ j : Fin m, ∑ ω, w ω * r ω (address ω j) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ _j : Fin m, C := Finset.sum_le_sum (fun j _ => hlabel j)
    _ = _ := by simp

/-- Fixed-budget consequence of a finite, possibly redundant, address cover. -/
lemma fixed_budget_covered (w : Ω → ℝ) (O : A → H →ₗᵢ[ℂ] H) (X Y : Ω → I → A)
    (ψ φ : ℕ → Ω → I → H) (T m : ℕ) (C : ℝ) (address : Ω → Fin m → I)
    (ψ₁ ψ₀ φ₁ φ₀ : Ω → H)
    (hw : ∀ ω, 0 ≤ w ω) (hweight : ∑ ω, w ω = 1)
    (hstart : ∀ ω, (preOverlap ψ φ 0 ω).re = 1)
    (hcont : ∀ t < T, ∀ ω, preOverlap ψ φ (t+1) ω = postOverlap O X Y ψ φ t ω)
    (hfinal : ∀ ω, preOverlap ψ φ T ω = inner ℂ (ψ₁ ω) (φ₁ ω) + inner ℂ (ψ₀ ω) (φ₀ ω))
    (hψ : ∀ ω, ‖ψ₁ ω‖^2 + ‖ψ₀ ω‖^2 = 1)
    (hφ : ∀ ω, ‖φ₁ ω‖^2 + ‖φ₀ ω‖^2 = 1)
    (hp : ∀ ω, (2:ℝ)/3 ≤ ‖ψ₁ ω‖^2)
    (hq : ∀ ω, ‖φ₁ ω‖^2 ≤ (1:ℝ)/3)
    (hC : 0 ≤ C)
    (hcover : ∀ ω i, X ω i ≠ Y ω i → ∃ j, address ω j = i)
    (hprod : ∀ t < T, ∀ j : Fin m,
      (∑ ω, w ω * ‖ψ t ω (address ω j)‖^2) *
      (∑ ω, w ω * ‖φ t ω (address ω j)‖^2) ≤ C^2) :
    1 - 2*Real.sqrt 2/3 ≤ 2*(T:ℝ)*((m:ℝ)*C) := by
  apply fixed_budget w O X Y ψ φ T ((m:ℝ)*C) ψ₁ ψ₀ φ₁ φ₀
    hw hweight hstart hcont hfinal hψ hφ hp hq
  intro t ht
  exact covered_query_cost w X Y ψ φ t m address C hw hC hcover (hprod t ht)

end PathPrinting.Adversary
