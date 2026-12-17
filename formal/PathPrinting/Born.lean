module

public import PathPrinting.WalkPulse
public import PathPrinting.Draw

@[expose] public section
noncomputable section
namespace PathPrinting

open MeasureTheory ProbabilityTheory

variable {C I X E : Type} [Fintype C] [Fintype I] [Fintype E]

/-- Point probabilities obtained by measuring the entire product basis
and reading the indicated classical function of the measurement. -/
def Born (v : C → EuclideanSpace ℝ I) (read : C × I → X) (μ : PMF X) : Prop :=
  ∀ x, μ x = ENNReal.ofReal (by classical exact ∑ y : C × I,
    if (read y) = x then (v y.1 y.2)^2 else 0)

def onBlank (o : C) (tag : I → X) (null : X) (y : C × I) : X :=
  by classical exact if y.1 = o then tag y.2 else null

private theorem blank_sum (v : C → EuclideanSpace ℝ I) (o : C)
    (hv : ∑ j, ‖v j‖^2 = 1) (tag : I → X) (null x : X) :
    (by classical exact (∑ y : C × I, if onBlank o tag null y = x then (v y.1 y.2)^2 else 0) =
    (∑ i : I, if tag i = x then (v o i)^2 else 0) +
      if null = x then 1 - ‖v o‖^2 else 0) := by
  classical
  rw [Fintype.sum_prod_type]
  have hs : ∑ j ∈ Finset.univ.erase o, ‖v j‖^2 = 1 - ‖v o‖^2 := by
    have h := Finset.add_sum_erase Finset.univ (fun j => ‖v j‖^2) (Finset.mem_univ o)
    rw [hv] at h
    linarith
  rw [← Finset.add_sum_erase Finset.univ
    (fun j => ∑ i : I, if onBlank o tag null (j,i) = x then (v j i)^2 else 0)
    (Finset.mem_univ o)]
  simp only [onBlank]
  congr 1
  by_cases hx : null = x
  · simp only [hx, ite_true]
    rw [← hs]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j ≠ o := (Finset.mem_erase.mp hj).1
    simp [hj', EuclideanSpace.real_norm_sq_eq]
  · simp only [hx, ite_false]
    apply Finset.sum_eq_zero
    intro j hj
    have hj' : j ≠ o := (Finset.mem_erase.mp hj).1
    simp [hj', hx]

theorem Born.draw (v : C → EuclideanSpace ℝ I) (o : C)
    (hv : ∑ j, ‖v j‖^2 = 1) (tag : I → Option E) (hw : ‖v o‖ ≤ 1) :
    Born v (onBlank o tag none) (Events.draw tag (v o) hw) := by
  classical
  intro x
  rw [Events.draw, PMF.ofFintype_apply, Events.outcome_eq_sum, blank_sum v o hv]
  simp only [Finset.sum_filter, Set.mem_singleton_iff]
  congr 2
  by_cases h : none = x <;> simp [h]

theorem Born.binary (v : C → EuclideanSpace ℝ I) (o : C)
    (hv : ∑ j, ‖v j‖^2 = 1) (hp : ‖v o‖^2 ∈ Set.Icc (0:ℝ) 1) :
    Born v (onBlank o (fun _ => true) false) (Forest.binaryPMF _ hp) := by
  classical
  intro x
  rw [blank_sum v o hv]
  cases x <;> simp [Forest.binaryPMF, Forest.binary, Measure.toPMF_apply,
    EuclideanSpace.real_norm_sq_eq, ENNReal.ofReal]
    <;> apply Subtype.ext <;> simp [unitInterval.toNNReal, unitInterval.symm]
    <;> first
      | simpa [EuclideanSpace.real_norm_sq_eq] using hp.2
      | simpa [EuclideanSpace.real_norm_sq_eq] using hp.1

end PathPrinting
