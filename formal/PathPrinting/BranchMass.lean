module

public import PathPrinting.BranchHistory
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred.Press
variable {I A H B C V : Type} [Fintype I] [Fintype B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (p : Press I A H B C V)

def weights (o : I → A) (T : ℕ) : PMF (Log B T) :=
  PMF.ofFintype (fun l => ENNReal.ofReal (‖p.branch o T l‖^2)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),p.total,ENNReal.ofReal_one])

theorem weights_apply (o : I → A) (T : ℕ) (l : Log B T) :
    p.weights o T l = ENNReal.ofReal (‖p.branch o T l‖^2) := PMF.ofFintype_apply _ _

def output (o : I → A) (T : ℕ) : PMF (List V) :=
  (p.weights o T).map (fun l => (p.record l).2)

theorem output_prob [DecidableEq V] (o : I → A) (T : ℕ) (w : List V) :
    ((p.output o T) w).toReal =
      ∑ l : Log B T, if (p.record l).2 = w then ‖p.branch o T l‖^2 else 0 := by
  classical
  rw [output,PMF.map_apply,tsum_fintype,ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hw : (p.record l).2 = w
    · simp [hw,p.weights_apply]
    · simp [hw,Ne.symm hw]
  · intro l _
    split
    · exact (p.weights o T).apply_ne_top l
    · simp

end PathPrinting.Deferred.Press
