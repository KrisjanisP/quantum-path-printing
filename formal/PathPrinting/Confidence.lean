module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp

@[expose] public section

namespace PathPrinting.Confidence

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

noncomputable def sampleMean (Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ Finset.range n, Y i ω) / (n:ℝ)

/-- Two-sided bounded-variable Hoeffding inequality for independent trials. -/
lemma sample_mean_tail (Y : ℕ → Ω → ℝ) (p ε : ℝ) (n : ℕ)
    (hn : 0 < n) (hε : 0 ≤ ε)
    (hmeas : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (0:ℝ) 1)
    (hmean : ∀ i, ∫ ω, Y i ω ∂μ = p) :
    μ.real {ω | ε ≤ |sampleMean Y n ω - p|} ≤ 2*Real.exp (-2*(n:ℝ)*ε^2) := by
  let X : ℕ → Ω → ℝ := fun i ω => Y i ω - p
  have hX : iIndepFun X μ := by
    simpa [X, Function.comp_def] using hind.comp (fun _ x => x-p) (by intro i; fun_prop)
  have hneg : iIndepFun (fun i ω => -X i ω) μ := by
    simpa [Function.comp_def] using hX.comp (fun _ x => -x) (by intro i; fun_prop)
  have hsub : ∀ i, HasSubgaussianMGF (X i) (1/4) μ := by
    intro i
    have h := hasSubgaussianMGF_of_mem_Icc (a := (0:ℝ)) (b := 1) (hmeas i).aemeasurable (hb i)
    rw [hmean i] at h
    convert h using 1; norm_num [X]
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have he : 0 ≤ (n:ℝ)*ε := mul_nonneg hnR.le hε
  have hplus := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hX
    (n := n) (fun i _ => hsub i) he
  have hminus := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hneg
    (n := n) (fun i _ => (hsub i).neg) he
  have hexp : -((n:ℝ)*ε)^2 / (2*(n:ℝ)*(1/4:ℝ)) = -2*(n:ℝ)*ε^2 := by
    field_simp
    ring
  norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at hplus hminus
  rw [hexp] at hplus hminus
  have hsum (ω : Ω) : (∑ i ∈ Finset.range n, X i ω) = (n:ℝ)*(sampleMean Y n ω-p) := by
    simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sampleMean]
    field_simp
  let P : Set Ω := {ω | (n:ℝ)*ε ≤ ∑ i ∈ Finset.range n, X i ω}
  let N : Set Ω := {ω | (n:ℝ)*ε ≤ ∑ i ∈ Finset.range n, -X i ω}
  have hsubset : {ω | ε ≤ |sampleMean Y n ω-p|} ⊆ P ∪ N := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, le_abs] at hω
    simp only [Set.mem_union, P, N, Set.mem_ofPred_eq, Finset.sum_neg_distrib, hsum]
    rcases hω with h | h
    · left; nlinarith
    · right; nlinarith
  calc
    _ ≤ μ.real (P ∪ N) := measureReal_mono hsubset
    _ ≤ μ.real P + μ.real N := measureReal_union_le _ _
    _ ≤ 2*Real.exp (-2*(n:ℝ)*ε^2) := by
      dsimp [P, N]
      linarith

/-- A deterministic bias in the mean is absorbed by enlarging the tolerance. -/
lemma sample_mean_bias_tail (Y : ℕ → Ω → ℝ) (p q ε δ : ℝ) (n : ℕ)
    (hn : 0 < n) (hε : 0 ≤ ε)
    (hmeas : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (0:ℝ) 1)
    (hmean : ∀ i, ∫ ω, Y i ω ∂μ = p) (hbias : |p-q| ≤ δ) :
    μ.real {ω | ε+δ ≤ |sampleMean Y n ω - q|} ≤ 2*Real.exp (-2*(n:ℝ)*ε^2) := by
  apply (measureReal_mono (μ := μ) ?_).trans (sample_mean_tail μ Y p ε n hn hε hmeas hind hb hmean)
  intro ω hω
  have h := abs_sub_le (sampleMean Y n ω) p q
  simp only [Set.mem_ofPred_eq] at hω ⊢
  linarith

/-- The usual logarithmic sample-size criterion gives failure at most `η`. -/
lemma sample_mean_tail_le (Y : ℕ → Ω → ℝ) (p ε η : ℝ) (n : ℕ)
    (hn : 0 < n) (hε : 0 ≤ ε) (hη : 0 < η)
    (hmeas : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (0:ℝ) 1)
    (hmean : ∀ i, ∫ ω, Y i ω ∂μ = p)
    (hlog : Real.log (2/η) ≤ 2*(n:ℝ)*ε^2) :
    μ.real {ω | ε ≤ |sampleMean Y n ω - p|} ≤ η := by
  have hηne : η ≠ 0 := ne_of_gt hη
  have hlog' : Real.log (2/η) = -Real.log (η/2) := by
    rw [Real.log_div (by norm_num) hηne, Real.log_div hηne (by norm_num)]
    ring
  have harg : -2*(n:ℝ)*ε^2 ≤ Real.log (η/2) := by linarith
  have hexp : Real.exp (-2*(n:ℝ)*ε^2) ≤ η/2 := by
    calc
      _ ≤ Real.exp (Real.log (η/2)) := Real.exp_le_exp.mpr harg
      _ = _ := Real.exp_log (by positivity)
  exact (sample_mean_tail μ Y p ε n hn hε hmeas hind hb hmean).trans (by linarith)

/-- The same sample-size criterion applies after the bias allowance. -/
lemma sample_mean_bias_tail_le (Y : ℕ → Ω → ℝ) (p q ε δ η : ℝ) (n : ℕ)
    (hn : 0 < n) (hε : 0 ≤ ε) (hη : 0 < η)
    (hmeas : ∀ i, Measurable (Y i)) (hind : iIndepFun Y μ)
    (hb : ∀ i, ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (0:ℝ) 1)
    (hmean : ∀ i, ∫ ω, Y i ω ∂μ = p) (hbias : |p-q| ≤ δ)
    (hlog : Real.log (2/η) ≤ 2*(n:ℝ)*ε^2) :
    μ.real {ω | ε+δ ≤ |sampleMean Y n ω - q|} ≤ η := by
  apply (measureReal_mono (μ := μ) ?_).trans
    (sample_mean_tail_le μ Y p ε η n hn hε hη hmeas hind hb hmean hlog)
  intro ω hω
  have h := abs_sub_le (sampleMean Y n ω) p q
  simp only [Set.mem_ofPred_eq] at hω ⊢
  linarith

end PathPrinting.Confidence
