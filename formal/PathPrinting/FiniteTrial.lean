module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Measure.Real
public import PathPrinting.Batch

@[expose] public section

namespace PathPrinting.Confidence

open MeasureTheory
open scoped BigOperators

variable {Ω I A : Type} [MeasurableSpace Ω] [MeasurableSpace I]
  [MeasurableSingletonClass I] [Fintype I]

noncomputable def finiteLaw (μ : Measure Ω) [IsProbabilityMeasure μ] {data : Ω → I}
    (_hm : Measurable data) (eval : I → A) : PMF A :=
  (μ.map data).toPMF.map eval

theorem finiteLaw_event (μ : Measure Ω) [IsProbabilityMeasure μ] {data : Ω → I}
    (hm : Measurable data) (eval : I → A) (s : Set A) :
    (finiteLaw μ hm eval).toOuterMeasure s = μ {ω | eval (data ω) ∈ s} := by
  rw [finiteLaw, PMF.toOuterMeasure_map_apply,
    ← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.to_countable _).measurableSet,
    Measure.toPMF_toMeasure, Measure.map_apply hm (Set.to_countable _).measurableSet]
  rfl

theorem finiteLaw_support (μ : Measure Ω) [IsProbabilityMeasure μ] {data : Ω → I}
    (hm : Measurable data) (eval : I → A) {x : A}
    (hx : x ∈ (finiteLaw μ hm eval).support) : ∃ ω, eval (data ω) = x := by
  classical
  by_contra h
  have hz : μ {ω | eval (data ω) ∈ ({x} : Set A)} = 0 := by
    have : {ω | eval (data ω) ∈ ({x} : Set A)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun he => h ⟨ω, he⟩
    rw [this, measure_empty]
  rw [← finiteLaw_event μ hm eval, PMF.toOuterMeasure_apply_singleton] at hz
  exact (PMF.mem_support_iff _ _).mp hx hz

def takeSlots {I X : Type} (n : ℕ) (u : I → ℕ → X) : I → Fin n → X :=
  fun i j => u i j.val

def padSlots {I X : Type} {n : ℕ} (x : X) (u : I → Fin n → X) : I → ℕ → X :=
  fun i j => if h : j < n then u i ⟨j, h⟩ else x

theorem measurable_takeSlots {I X : Type} [MeasurableSpace X] (n : ℕ) :
    Measurable (takeSlots (I := I) (X := X) n) := by
  apply Measurable.of_eval
  intro i
  apply Measurable.of_eval
  intro j
  exact (measurable_pi_apply j.val).comp (measurable_pi_apply i)

theorem estimate_pad {I : Type} (n : ℕ) (u : I → ℕ → Bool) :
    estimate n (padSlots false (takeSlots n u)) = estimate n u := by
  funext i
  unfold estimate sampleMean
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp [bit, padSlots, takeSlots, Finset.mem_range.mp hj]

end PathPrinting.Confidence
