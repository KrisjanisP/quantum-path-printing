module

public import PathPrinting.OccurrenceBatch
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section
noncomputable section

namespace PathPrinting.Electrical

open MeasureTheory ProbabilityTheory
open scoped BigOperators

/-- The sample space, including the null outcome, has the discrete sigma-algebra. -/
local instance {E : Type*} : MeasurableSpace (Option E) := ⊤

theorem iid_indicator {E : Type*} [Fintype E]
    (μ : Measure (Option E)) [IsProbabilityMeasure μ]
    (s : Set E) :
    IndicatorLaw (Measure.infinitePi (fun _ : ℕ => μ)) (fun i ω => ω i) s
      (μ.real (some '' s)) := by
  classical
  let f : Option E → ℝ := fun x => if x ∈ some '' s then 1 else 0
  have hf : Measurable f := measurable_of_finite f
  refine ⟨?_, ?_, ?_⟩
  · intro i
    change Measurable (fun ω : ℕ → Option E => f (ω i))
    exact hf.comp (measurable_pi_apply i)
  · change iIndepFun (fun i (ω : ℕ → Option E) => f (ω i)) _
    exact iIndepFun_infinitePi (fun _ : ℕ => hf)
  · intro i
    have hm := integral_map (μ := Measure.infinitePi (fun _ : ℕ => μ))
      (measurable_pi_apply i).aemeasurable hf.stronglyMeasurable.aestronglyMeasurable
    have he : Measure.map (fun ω : ℕ → Option E => ω i)
        (Measure.infinitePi (fun _ : ℕ => μ)) = μ := Measure.infinitePi_map_eval _ _
    rw [he] at hm
    have hs : MeasurableSet (some '' s : Set (Option E)) := (Set.toFinite _).measurableSet
    have hi : ∫ x, f x ∂μ = μ.real (some '' s) := by
      simpa [f, Set.indicator] using (integral_indicator_one (μ := μ) hs)
    simpa [indicator, f] using hm.symm.trans hi

theorem no_occurrences {E : Type*} [Fintype E]
    (μ : Measure (Option E)) [IsProbabilityMeasure μ]
    (s : Set E) (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => μ)).real {ω | occurrences ω s n = ∅} =
      (1 - μ.real (some '' s))^n := by
  classical
  have hs : MeasurableSet (some '' s : Set (Option E)) := (Set.toFinite _).measurableSet
  have hset : {ω : ℕ → Option E | occurrences ω s n = ∅} =
      Set.pi (↑(Finset.range n) : Set ℕ) (fun _ => (some '' s)ᶜ) := by
    ext ω
    simp [occurrences, Finset.filter_eq_empty_iff, Set.mem_pi]
  rw [hset]
  unfold Measure.real
  rw [Measure.infinitePi_pi _ (by intros; exact hs.compl)]
  simp only [Finset.prod_const, Finset.card_range, ENNReal.toReal_pow]
  have hc : μ.real (some '' s)ᶜ = 1 - μ.real (some '' s) := by
    rw [measureReal_compl hs]
    simp
  exact congrArg (fun x : ℝ => x^n) hc

end PathPrinting.Electrical
