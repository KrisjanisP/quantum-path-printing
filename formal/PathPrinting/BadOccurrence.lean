module

public import PathPrinting.OccurrenceLaw

@[expose] public section
noncomputable section

namespace PathPrinting.Electrical

open MeasureTheory ProbabilityTheory
open scoped BigOperators

local instance rowMeasurable {E : Type*} : MeasurableSpace (Option E) := ⊤

/-- All scales are tested on one row, before using that row to choose
a scale. Only the draws, not the scale events, are independent. -/
theorem bad_occurrence_union {E ι : Type*} [Fintype E]
    (ν : Measure (Option E)) [IsProbabilityMeasure ν]
    (s : ι → Set E) (T : Finset ι) (q δ : ℝ) (n k : ℕ)
    (hq : 0 < q) (hδ : 0 < δ) (hn : 0 < n)
    (hmass : ∀ i ∈ T, ν.real (some '' s i) ≤ q / 4)
    (hlog : Real.log (2 / δ) ≤ 2 * (n : ℝ) * (q / 16)^2)
    (hk : k = ⌈q * n⌉₊) :
    (Measure.infinitePi (fun _ : ℕ => ν)).real
      {ω | ∃ i ∈ T, k ≤ (occurrences ω (s i) n).card} ≤ T.card * δ := by
  classical
  let μ := Measure.infinitePi (fun _ : ℕ => ν)
  let A : ι → Set (ℕ → Option E) := fun i =>
    {ω | k ≤ (occurrences ω (s i) n).card}
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hklo : q * n ≤ (k : ℝ) := by
    rw [hk]
    exact Nat.le_ceil _
  have hbound : ∀ i ∈ T, μ.real (A i) ≤ δ := by
    intro i hi
    have law := iid_indicator ν (s i)
    have hb (j : ℕ) :
        ∀ᵐ ω ∂μ, indicator (fun i ω => ω i) (s i) j ω ∈ Set.Icc (0:ℝ) 1 := by
      filter_upwards with ω
      simp only [indicator]
      split <;> norm_num
    have ht := Confidence.sample_mean_tail_le μ (indicator (fun i ω => ω i) (s i))
      (ν.real (some '' s i)) (q / 16) δ n hn (by positivity) hδ
      law.measurable law.independent hb law.mean hlog
    apply (measureReal_mono (μ := μ) ?_).trans ht
    intro ω hω
    have hc : (k : ℝ) ≤ (occurrences ω (s i) n).card := by exact_mod_cast hω
    have hm := hmass i hi
    have hs : q ≤ ((occurrences ω (s i) n).card : ℝ) / n := by
      apply (le_div_iff₀ hnR).2
      linarith
    change q / 16 ≤ |Confidence.sampleMean (indicator (fun i ω => ω i) (s i)) n ω - ν.real (some '' s i)|
    rw [Confidence.sampleMean, sum_indicator]
    have : q / 16 ≤ ((occurrences ω (s i) n).card : ℝ) / n - ν.real (some '' s i) := by
      linarith
    exact this.trans (le_abs_self _)
  calc
    _ = μ.real (⋃ i ∈ T, A i) := by congr 1; ext ω; simp [A]
    _ ≤ ∑ i ∈ T, μ.real (A i) := measureReal_biUnion_finset_le T A
    _ ≤ ∑ _i ∈ T, δ := Finset.sum_le_sum hbound
    _ = T.card * δ := by simp

end PathPrinting.Electrical
