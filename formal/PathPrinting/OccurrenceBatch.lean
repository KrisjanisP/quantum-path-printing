module

public import PathPrinting.Confidence
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

namespace PathPrinting.Electrical

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable def occurrences {E : Type*} (X : ℕ → Option E) (s : Set E)
    (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (fun i => X i ∈ some '' s)

noncomputable def indicator {E Ω : Type*} (X : ℕ → Ω → Option E)
    (s : Set E) (i : ℕ) (ω : Ω) : ℝ := by
  classical
  exact if X i ω ∈ some '' s then 1 else 0

structure IndicatorLaw {E Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → Option E) (s : Set E) (p : ℝ) : Prop where
  measurable : ∀ i, Measurable (indicator X s i)
  independent : iIndepFun (indicator X s) μ
  mean : ∀ i, ∫ ω, indicator X s i ω ∂μ = p

lemma sum_indicator {E Ω : Type*} (X : ℕ → Ω → Option E) (s : Set E)
    (n : ℕ) (ω : Ω) :
    (∑ i ∈ Finset.range n, indicator X s i ω) =
      ((occurrences (fun i => X i ω) s n).card : ℝ) := by
  classical
  simp [indicator, occurrences, Finset.sum_boole]

theorem batch_failure {E Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → Option E)
    (marks noncentral : Set E) (p u q δ ε : ℝ) (n k : ℕ)
    (hp : IndicatorLaw μ X marks p) (hu : IndicatorLaw μ X noncentral u)
    (hq : 0 < q) (hδ : 0 < δ) (hε : ε ≤ q / 16)
    (hmark : 64 * q - ε ≤ p) (hnon : u ≤ 2 * (q / 1024) + ε)
    (hn : 1 ≤ q * n)
    (hlog : Real.log (4 / δ) ≤ 2 * (n : ℝ) * (q / 16)^2)
    (hk : k = ⌈q * n⌉₊) :
    μ.real {ω | ¬ (4 * k ≤ (occurrences (fun i => X i ω) marks n).card ∧
      4 * (occurrences (fun i => X i ω) noncentral n).card < k)} ≤ δ := by
  have hn0 : 0 < n := by
    by_contra h
    have : n = 0 := Nat.eq_zero_of_not_pos h
    simp [this] at hn
    linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hb (s : Set E) (i : ℕ) :
      ∀ᵐ ω ∂μ, indicator X s i ω ∈ Set.Icc (0:ℝ) 1 := by
    filter_upwards with ω
    classical
    simp only [indicator]
    split <;> norm_num
  have hlog' : Real.log (2 / (δ / 2)) ≤ 2 * (n : ℝ) * (q / 16)^2 := by
    convert hlog using 1; congr 1; ring
  have hm := Confidence.sample_mean_tail_le μ (indicator X marks) p (q/16) (δ/2)
    n hn0 (by positivity) (by positivity) hp.measurable hp.independent (hb marks) hp.mean hlog'
  have hu' := Confidence.sample_mean_tail_le μ (indicator X noncentral) u (q/16) (δ/2)
    n hn0 (by positivity) (by positivity) hu.measurable hu.independent (hb noncentral) hu.mean hlog'
  have hklo : q * n ≤ (k : ℝ) := by
    rw [hk]
    exact Nat.le_ceil _
  have hkhi : (k : ℝ) ≤ 2 * q * n := by
    rw [hk]
    have h := Nat.ceil_lt_add_one (show 0 ≤ q * (n : ℝ) by positivity)
    nlinarith
  let A : Set Ω := {ω | q/16 ≤ |Confidence.sampleMean (indicator X marks) n ω - p|}
  let B : Set Ω := {ω | q/16 ≤ |Confidence.sampleMean (indicator X noncentral) n ω - u|}
  have hsub : {ω | ¬ (4 * k ≤ (occurrences (fun i => X i ω) marks n).card ∧
      4 * (occurrences (fun i => X i ω) noncentral n).card < k)} ⊆ A ∪ B := by
    intro ω hω
    by_contra h
    have hA : ω ∉ A := fun ha => h (Set.mem_union_left B ha)
    have hB : ω ∉ B := fun hb => h (Set.mem_union_right A hb)
    have ha : |Confidence.sampleMean (indicator X marks) n ω - p| < q/16 := by
      simpa [A, not_le] using hA
    have hb' : |Confidence.sampleMean (indicator X noncentral) n ω - u| < q/16 := by
      simpa [B, not_le] using hB
    have ha' := (abs_lt.mp ha).1
    have hb'' := (abs_lt.mp hb').2
    simp only [Confidence.sampleMean, sum_indicator] at ha' hb''
    have hm' : (4 : ℝ) * k ≤ (occurrences (fun i => X i ω) marks n).card := by
      have hs : p - q/16 < (occurrences (fun i => X i ω) marks n).card / (n:ℝ) := by linarith
      have hs' := (lt_div_iff₀ hnR).mp hs
      have hp' := mul_le_mul_of_nonneg_right hmark hnR.le
      have he' := mul_le_mul_of_nonneg_right hε hnR.le
      nlinarith
    have hu'' : (4 : ℝ) * (occurrences (fun i => X i ω) noncentral n).card < k := by
      have hs : ((occurrences (fun i => X i ω) noncentral n).card : ℝ) / n < u + q/16 := by linarith
      have hs' := (div_lt_iff₀ hnR).mp hs
      have hu''' := mul_le_mul_of_nonneg_right hnon hnR.le
      have he' := mul_le_mul_of_nonneg_right hε hnR.le
      nlinarith
    have hmnat : 4 * k ≤ (occurrences (fun i => X i ω) marks n).card := by exact_mod_cast hm'
    have hunat : 4 * (occurrences (fun i => X i ω) noncentral n).card < k := by exact_mod_cast hu''
    exact hω ⟨hmnat, hunat⟩
  calc
    _ ≤ μ.real (A ∪ B) := measureReal_mono hsub
    _ ≤ μ.real A + μ.real B := measureReal_union_le _ _
    _ ≤ δ := by dsimp [A, B] at *; linarith

end PathPrinting.Electrical
