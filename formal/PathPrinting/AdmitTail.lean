module

public import PathPrinting.AdmitRank

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical

open MeasureTheory

local instance admitTailMeas {E : Type} : MeasurableSpace (Option E) := ⊤

def lowTail {E : Type} [Fintype E] (ν : Measure (Option E)) [IsProbabilityMeasure ν]
    (f : E → ℝ) (q : ℝ) : Set E :=
  {e | ν.real (some '' {a | f a ≤ f e}) < q / 2}

theorem lowTail_mass {E : Type} [Fintype E] (ν : Measure (Option E))
    [IsProbabilityMeasure ν] (f : E → ℝ) (q : ℝ) (hq : 0 < q) :
    ν.real (some '' lowTail ν f q) ≤ q / 2 := by
  classical
  let s := (Set.toFinite (lowTail ν f q)).toFinset
  by_cases hs : s.Nonempty
  · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s f hs
    have hm' : m ∈ lowTail ν f q := by simpa [s] using hm
    have hsub : some '' lowTail ν f q ⊆ some '' {a | f a ≤ f m} := by
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨a, hmax a (by simpa [s] using ha), rfl⟩
    exact (measureReal_mono hsub).trans (le_of_lt hm')
  · have he : lowTail ν f q = ∅ := by
      ext a
      simp only [Set.mem_empty_iff_false, iff_false]
      intro ha
      exact hs ⟨a, by simpa [s] using ha⟩
    simp only [he, Set.image_empty, measureReal_empty]
    positivity

theorem lowTail_failure {E : Type} [Fintype E] (ν : Measure (Option E))
    [IsProbabilityMeasure ν] (f : E → ℝ) (q : ℝ)
    {δ : ℝ} {n k : ℕ} (hq : 0 < q) (hδ : 0 < δ) (hn : 0 < n)
    (hlog : Real.log (2 / δ) ≤ 2 * (n : ℝ) * (q / 16)^2)
    (hk : k = ⌈q * n⌉₊) :
    (Measure.infinitePi (fun _ : ℕ => ν)).real
      {ω | k ≤ (occurrences ω (lowTail ν f q) n).card} ≤ δ := by
  classical
  let μ := Measure.infinitePi (fun _ : ℕ => ν)
  let s := lowTail ν f q
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hklo : q * n ≤ (k : ℝ) := by
    rw [hk]
    exact Nat.le_ceil _
  have law := iid_indicator ν s
  have hb (j : ℕ) :
      ∀ᵐ ω ∂μ, indicator (fun i ω => ω i) s j ω ∈ Set.Icc (0:ℝ) 1 := by
    filter_upwards with ω
    simp only [indicator]
    split <;> norm_num
  have ht := Confidence.sample_mean_tail_le μ (indicator (fun i ω => ω i) s)
    (ν.real (some '' s)) (q / 16) δ n hn (by positivity) hδ
    law.measurable law.independent hb law.mean hlog
  apply (measureReal_mono (μ := μ) ?_).trans ht
  intro ω hω
  have hc : (k : ℝ) ≤ (occurrences ω s n).card := by exact_mod_cast hω
  have hm := lowTail_mass ν f q hq
  have hs : q ≤ ((occurrences ω s n).card : ℝ) / n := by
    apply (le_div_iff₀ hnR).2
    linarith
  change q / 16 ≤ |Confidence.sampleMean (indicator (fun i ω => ω i) s) n ω - ν.real (some '' s)|
  rw [Confidence.sampleMean, sum_indicator]
  have : q / 16 ≤ ((occurrences ω s n).card : ℝ) / n - ν.real (some '' s) := by
    dsimp [s] at *
    linarith
  exact this.trans (le_abs_self _)

end PathPrinting.Electrical
