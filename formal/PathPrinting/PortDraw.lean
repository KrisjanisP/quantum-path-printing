module

public import PathPrinting.Draw

@[expose] public section
noncomputable section

namespace PathPrinting.Events

open scoped BigOperators

/-- A deterministic relabeling may merge live outcomes, including into
null, provided the failed-comparison outcome is still null. -/
theorem draw_map {I E A : Type} [Fintype I] [Fintype E] [Fintype A]
    (tag : I → Option E) (w : EuclideanSpace ℝ I) (hw : ‖w‖ ≤ 1)
    (f : Option E → Option A) (hn : f none = none) :
    (draw tag w hw).map f = draw (fun i => f (tag i)) w hw := by
  classical
  ext a
  rw [PMF.map_apply, tsum_fintype]
  have hsum : (∑ e : Option E, if a = f e then (draw tag w hw) e else 0) =
      ∑ e ∈ Finset.univ.filter (fun e => a = f e), (draw tag w hw) e :=
    (Finset.sum_filter _ _).symm
  have heq : (∑ e : Option E, @ite _ (a = f e) (Classical.propDecidable _)
      ((draw tag w hw) e) 0) =
      ∑ e ∈ Finset.univ.filter (fun e => a = f e), (draw tag w hw) e := by
    rw [← hsum]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> rfl
  rw [heq]
  simp only [draw, PMF.ofFintype_apply]
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun e _ => (outcome_mem_Icc tag w {e} hw).1)]
  have hp : (∑ e ∈ Finset.univ.filter (fun e => a = f e), outcome tag w {e}) =
      outcome tag w {e | a = f e} := by
    convert outcome_sum_singletons tag w {e | a = f e} using 1
    simp only [Finset.sum_filter, Set.mem_ofPred_eq]
  rw [hp]
  congr 1
  rw [outcome_eq_sum, outcome_eq_sum]
  simp [hn, eq_comm]

end PathPrinting.Events
