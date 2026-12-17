module

public import PathPrinting.AdmitTail

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical

open MeasureTheory Confidence

local instance admitFreshMeas {E : Type} : MeasurableSpace (Option E) := ⊤

theorem fresh_failure {E : Type} [Fintype E] (ν : Measure (Option E))
    [IsProbabilityMeasure ν] (s : Set E) {q δ : ℝ} {n k : ℕ}
    (hq : 0 < q) (hδ : 0 < δ) (hn : 1 ≤ q * n)
    (hlog : Real.log (2 / δ) ≤ 2 * (n : ℝ) * (q / 16)^2)
    (hk : k = ⌈q * n⌉₊) (hs : q / 2 ≤ ν.real (some '' s)) :
    (Measure.infinitePi (fun _ : ℕ => ν)).real
      {ω | 4 * (occurrences ω s n).card < k} ≤ δ := by
  classical
  let μ := Measure.infinitePi (fun _ : ℕ => ν)
  have hnpos : 0 < n := by
    by_contra h
    have : n = 0 := by omega
    norm_num [this] at hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have law := iid_indicator ν s
  have hb (j : ℕ) :
      ∀ᵐ ω ∂μ, indicator (fun i ω => ω i) s j ω ∈ Set.Icc (0:ℝ) 1 := by
    filter_upwards with ω
    simp only [indicator]
    split <;> norm_num
  have ht := sample_mean_tail_le μ (indicator (fun i ω => ω i) s)
    (ν.real (some '' s)) (q / 16) δ n hnpos (by positivity) hδ
    law.measurable law.independent hb law.mean hlog
  apply (measureReal_mono (μ := μ) ?_).trans ht
  intro ω hω
  have hc : (4 : ℝ) * (occurrences ω s n).card + 1 ≤ k := by
    exact_mod_cast hω
  have hceil : (k : ℝ) < q * n + 1 := by
    rw [hk]
    exact Nat.ceil_lt_add_one (by positivity)
  have hmean : ((occurrences ω s n).card : ℝ) / n < q / 4 := by
    apply (div_lt_iff₀ hnR).2
    nlinarith
  change q / 16 ≤ |sampleMean (indicator (fun i ω => ω i) s) n ω - ν.real (some '' s)|
  rw [sampleMean, sum_indicator]
  have : q / 16 ≤ -( ((occurrences ω s n).card : ℝ) / n - ν.real (some '' s)) := by
    linarith
  exact this.trans (neg_le_abs _)

theorem fresh_row {E : Type} [Fintype E] (ν : Measure (Option E))
    [IsProbabilityMeasure ν] (s : Set E) {q δ : ℝ} {n k : ℕ}
    (hq : 0 < q) (hδ : 0 < δ) (hn : 1 ≤ q * n)
    (hlog : Real.log (2 / δ) ≤ 2 * (n : ℝ) * (q / 16)^2)
    (hk : k = ⌈q * n⌉₊) (hs : q / 2 ≤ ν.real (some '' s)) (cost : ℕ) :
    Paid.Meets (chargedRow ν n cost)
      (fun d => k ≤ 4 * (occurrences (batchStream d) s n).card)
      ((n : ℝ) * cost) δ := by
  classical
  apply chargedRow_meets
  apply (measureReal_mono ?_).trans (fresh_failure ν s hq hδ hn hlog hk hs)
  intro ω hbad
  change ¬ k ≤ 4 * (occurrences (batchStream (fun i : Fin n => ω i.val)) s n).card at hbad
  change 4 * (occurrences ω s n).card < k
  simpa only [prefix_occurrences, not_le] using hbad

theorem tail_row {E : Type} [Fintype E] (ν : Measure (Option E))
    [IsProbabilityMeasure ν] (f : E → ℝ) {q δ : ℝ} {n k : ℕ}
    (hq : 0 < q) (hδ : 0 < δ) (hn : 1 ≤ q * n)
    (hlog : Real.log (2 / δ) ≤ 2 * (n : ℝ) * (q / 16)^2)
    (hk : k = ⌈q * n⌉₊) (cost : ℕ) :
    Paid.Meets (chargedRow ν n cost)
      (fun d => (occurrences (batchStream d) (lowTail ν f q) n).card < k)
      ((n : ℝ) * cost) δ := by
  classical
  have hnpos : 0 < n := by
    by_contra h
    have : n = 0 := by omega
    norm_num [this] at hn
  apply chargedRow_meets
  apply (measureReal_mono ?_).trans (lowTail_failure ν f q hq hδ hnpos hlog hk)
  intro ω hbad
  change ¬ (occurrences (batchStream (fun i : Fin n => ω i.val)) (lowTail ν f q) n).card < k at hbad
  change k ≤ (occurrences ω (lowTail ν f q) n).card
  simpa only [prefix_occurrences, not_lt] using hbad

end PathPrinting.Electrical
