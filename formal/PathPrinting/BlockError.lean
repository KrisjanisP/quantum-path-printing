module

public import PathPrinting.BlockMap
public import PathPrinting.IntegerLayer

@[expose] public section
noncomputable section
namespace PathPrinting.Comparison

open Slots
variable {I B : Type} [Fintype I] [Fintype B] {b k : ℕ}
  (U : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) (hu : ∀ v, ‖U v‖ = ‖v‖)

def zeroBlock (b k : ℕ) (z : ℝ) :=
  LinearMap.toContinuousLinearMap (liftOperator (realBlock z U b k))

def idealBlock (z : ℝ) :=
  LinearMap.toContinuousLinearMap (liftOperator (Geometric.inverseAverage z U))

theorem zeroBlock_spec (e : Ancillas b k × I ↪ B) (z : ℝ)
    (x : EuclideanSpace ℂ I) :
    zeroBlock U b k z x = takeZero e (paddedCircuit e z U hu (putZero e x)) :=
  (zero_block_apply e z U hu x).symm

include hu in
theorem zeroBlock_error [Nonempty I] (J a : ℕ) (hJ : 2 ≤ J) :
    let b := precisionBits J a
    let k := precisionStages J a
    let z := 1-1/(J:ℝ)
    ‖zeroBlock U b k z - idealBlock U z‖ ≤ 1/(2:ℝ)^a := by
  let b := precisionBits J a
  let k := precisionStages J a
  let z := 1-1/(J:ℝ)
  have hz : 0 < z ∧ z < 1 := clock_z (by exact_mod_cast hJ)
  have hU : ‖U‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [hu,one_mul]
  have h : ‖realBlock z U b k - Geometric.inverseAverage z U‖ ≤ 1/(2:ℝ)^a := by
    rw [norm_sub_rev]
    exact (run_success_error b k z hz.1.le hz.2 U hU (hadamard b)
      (hadamard_zero_row b) (hadamard_zero_col b)).trans (precision_delta J a hJ)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  exact liftOperator_error _ _ h x

end PathPrinting.Comparison
