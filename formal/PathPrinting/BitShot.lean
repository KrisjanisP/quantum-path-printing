module

public import PathPrinting.QubitReadout

@[expose] public section
noncomputable section
namespace PathPrinting

variable {B X : Type} [Fintype B] {μ : PMF X}

def shot (U : EuclideanSpace ℂ B ≃ₗᵢ[ℂ] EuclideanSpace ℂ B)
    (v : EuclideanSpace ℂ B) (hv : ‖v‖ = 1) (r : B → X) : PMF X := by
  classical
  let p : PMF B := PMF.ofFintype (fun i => ENNReal.ofReal (‖U v i‖^2)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg ‖U v i‖)]
    rw [← EuclideanSpace.norm_sq_eq, U.norm_map, hv]
    norm_num)
  exact p.map r

theorem Measures.shot_eq {U : EuclideanSpace ℂ B ≃ₗᵢ[ℂ] EuclideanSpace ℂ B}
    {v : EuclideanSpace ℂ B} {r : B → X} (h : Measures U v r μ) :
    shot U v h.1 r = μ := by
  classical
  ext x
  rw [h.2 x]
  simp only [shot, PMF.map_apply, tsum_fintype, PMF.ofFintype_apply]
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => by
    split <;> positivity)]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : r i = x
  · simp [hi]
  · simp [hi, Ne.symm hi]

end PathPrinting
