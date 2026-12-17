module

public import PathPrinting.Events
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section
noncomputable section

namespace PathPrinting.Events

open MeasureTheory
open scoped BigOperators

variable {I E : Type} [Fintype I] [Fintype E]

theorem outcome_sum_singletons (tag : I → Option E) (w : EuclideanSpace ℝ I)
    (S : Set (Option E)) :
    (by classical exact ∑ e ∈ Finset.univ.filter (fun e => e ∈ S), outcome tag w {e}) =
      outcome tag w S := by
  classical
  simp only [outcome_eq_sum, Finset.sum_add_distrib, Finset.sum_filter]
  simp only [Set.mem_singleton_iff]
  have hsum : (∑ e : Option E, if e ∈ S then
      ∑ i : I, if tag i = e then (w i)^2 else 0 else 0) =
      ∑ i : I, if tag i ∈ S then (w i)^2 else 0 := by
    calc
      _ = ∑ e : Option E, ∑ i : I, if e ∈ S then
          (if tag i = e then (w i)^2 else 0) else 0 := by
            simp only [Finset.sum_ite_irrel, Finset.sum_const_zero]
      _ = ∑ i : I, ∑ e : Option E, if e ∈ S then
          (if tag i = e then (w i)^2 else 0) else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        calc
          _ = ∑ e : Option E, if tag i = e then
              (if tag i ∈ S then (w i)^2 else 0) else 0 := by
                apply Finset.sum_congr rfl
                intro e _
                by_cases he : tag i = e
                · subst e; simp only [ite_true]
                · simp [he]
          _ = _ := by simp
  rw [hsum]
  simp

noncomputable def draw (tag : I → Option E) (w : EuclideanSpace ℝ I)
    (hw : ‖w‖ ≤ 1) : PMF (Option E) := by
  classical
  refine PMF.ofFintype (fun e => ENNReal.ofReal (outcome tag w {e})) ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => (outcome_mem_Icc tag w {e} hw).1)]
  have hu : ∑ e, outcome tag w {e} = 1 := by
    have hs := outcome_sum_singletons tag w Set.univ
    simp only [Set.mem_univ, Finset.filter_true] at hs
    rw [hs, ← Set.compl_empty, outcome_compl]
    simp [outcome, mask]
    ext i
    rfl
  rw [hu]
  simp

theorem draw_real [MeasurableSpace (Option E)] [MeasurableSingletonClass (Option E)]
    (tag : I → Option E) (w : EuclideanSpace ℝ I) (hw : ‖w‖ ≤ 1)
    (S : Set (Option E)) : (draw tag w hw).toMeasure.real S = outcome tag w S := by
  classical
  rw [Measure.real, (draw tag w hw).toMeasure_apply S.toFinite.measurableSet]
  rw [tsum_fintype]
  simp only [Set.indicator_apply]
  rw [← Finset.sum_filter]
  simp only [draw, PMF.ofFintype_apply]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => (outcome_mem_Icc tag w {e} hw).1)]
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun e _ => (outcome_mem_Icc tag w {e} hw).1))]
  exact outcome_sum_singletons tag w S

end PathPrinting.Events
