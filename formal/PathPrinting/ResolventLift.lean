module

public import PathPrinting.BlockError

@[expose] public section
noncomputable section
namespace PathPrinting.Comparison

variable {I : Type} [Fintype I]

def complexOp (U : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) :=
  LinearMap.toContinuousLinearMap (liftOperator U)

private theorem complexOp_add (U V : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) :
    complexOp (U + V) = complexOp U + complexOp V := by
  ext x i
  simp [complexOp, liftOperator_apply, Complex.ext_iff]

private theorem complexOp_smul (c : ℝ) (U : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) :
    complexOp (c • U) = c • complexOp U := by
  ext x i
  simp [complexOp, liftOperator_apply, Complex.ext_iff]

private theorem complexOp_one :
    complexOp (1 : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) = 1 := by
  ext x i
  simp [complexOp, liftOperator_apply]

private theorem complexOp_mul (U V : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) :
    complexOp (U * V) = complexOp U * complexOp V := by
  ext x i
  simp [complexOp, liftOperator_apply]

theorem idealBlock_eq (U : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)
    (hU : ‖U‖ ≤ 1) (z : ℝ) (hz : 0 ≤ z) (hz1 : z < 1) :
    idealBlock U z = Geometric.inverseAverage z (complexOp U) := by
  have hnorm : ‖complexOp U‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    have hzero : liftOperator (0 : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) x = 0 := by
      ext i
      simp [liftOperator_apply, Complex.ext_iff]
    have h := liftOperator_error U 0 (ε := 1) (by simpa using hU) x
    simpa [complexOp, hzero] using h
  have hreal := Geometric.inverseAverage_resolvent z hz hz1 U hU
  have hlift := congrArg complexOp hreal
  rw [complexOp_add, complexOp_smul, complexOp_smul, complexOp_one,
    complexOp_mul] at hlift
  change idealBlock U z = _ at hlift
  have hc := Geometric.inverseAverage_resolvent z hz hz1 (complexOp U) hnorm
  have hu : IsUnit (1 - z • complexOp U) :=
    isUnit_one_sub_of_norm_lt_one (Geometric.norm_smul_lt_one z hz hz1 _ hnorm)
  have hleft : (1 - z • complexOp U) * idealBlock U z = (1-z) • 1 := by
    simp only [sub_mul, one_mul]
    exact sub_eq_iff_eq_add.mpr hlift
  have hright : (1 - z • complexOp U) * Geometric.inverseAverage z (complexOp U) =
      (1-z) • 1 := by
    simp only [sub_mul, one_mul]
    exact sub_eq_iff_eq_add.mpr hc
  exact hu.mul_left_cancel (hleft.trans hright.symm)

end PathPrinting.Comparison
