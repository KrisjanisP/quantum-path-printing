module

public import PathPrinting.Reflection
public import PathPrinting.Approximation
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

@[expose] public section
noncomputable section

namespace PathPrinting.Reflection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def walkLinear (P Q : Projector H) : H →ₗ[ℝ] H :=
  ((2 : ℝ) • P.map - LinearMap.id).comp (LinearMap.id - (2 : ℝ) • Q.map)

lemma walkLinear_apply (P Q : Projector H) (x : H) :
    walkLinear P Q x = walk P Q x := by
  simp [walkLinear, walk, reflect]

lemma walk_norm (P Q : Projector H) (x : H) : ‖walk P Q x‖ = ‖x‖ := by
  have h := walk_norm_sq P Q x
  nlinarith [norm_nonneg (walk P Q x), norm_nonneg x]

def walkCLM (P Q : Projector H) : H →L[ℝ] H :=
  (walkLinear P Q).mkContinuous 1 (by intro x; simpa [walkLinear_apply] using (le_of_eq (walk_norm P Q x)))

@[simp] lemma walkCLM_apply (P Q : Projector H) (x : H) :
    walkCLM P Q x = walk P Q x := by simp [walkCLM, walkLinear_apply]

lemma walkCLM_norm_le (P Q : Projector H) : ‖walkCLM P Q‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simp [walk_norm]

def average (P Q : Projector H) (z : ℝ) (w : H) : H :=
  (Geometric.inverseAverage z (walkCLM P Q)) w

lemma average_resolvent [CompleteSpace H] (P Q : Projector H) (z : ℝ) (w : H)
    (hz : 0 < z) (hz1 : z < 1) :
    average P Q z w = (1-z) • w + z • walk P Q (average P Q z w) := by
  have h := Geometric.inverseAverage_resolvent z (le_of_lt hz) hz1 (walkCLM P Q) (walkCLM_norm_le P Q)
  have hw := congrArg (fun T : H →L[ℝ] H => T w) h
  simpa [average] using hw

lemma average_minimum [CompleteSpace H] (P Q : Projector H) (z : ℝ) (w : H)
    (hz : 0 < z) (hz1 : z < 1) (hw : P.map w = w) :
    Q.map (witness Q z (average P Q z w)) = witness Q z (average P Q z w) ∧
    objective P w (witness Q z (average P Q z w)) (penalty z) = ‖average P Q z w‖^2 ∧
    ∀ s, Q.map s = s → ‖average P Q z w‖^2 ≤ objective P w s (penalty z) :=
  reading_is_minimum P Q w (average P Q z w) z hz hz1 hw
    (average_resolvent P Q z w hz hz1)

lemma average_norm_le [CompleteSpace H] (P Q : Projector H) (z : ℝ) (w : H)
    (hz : 0 < z) (hz1 : z < 1) : ‖average P Q z w‖ ≤ ‖w‖ := by
  have h : ‖average P Q z w‖ ≤ (1-z)*‖w‖ + z*‖average P Q z w‖ := by
    calc
      ‖average P Q z w‖ = ‖(1-z) • w + z • walk P Q (average P Q z w)‖ :=
        congrArg norm (average_resolvent P Q z w hz hz1)
      _ ≤ ‖(1-z) • w‖ + ‖z • walk P Q (average P Q z w)‖ := norm_add_le _ _
      _ = _ := by simp [norm_smul, Real.norm_eq_abs, abs_of_pos hz,
        abs_of_pos (by linarith : 0 < 1-z), walk_norm]
  nlinarith

def projectOnto (K : Submodule ℝ H) [K.HasOrthogonalProjection] : Projector H where
  map := K.starProjection.toLinearMap
  symmetric := K.starProjection_isSymmetric
  idem x := K.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem x)

lemma projectOnto_fixed (K : Submodule ℝ H) [K.HasOrthogonalProjection] (x : H) :
    (projectOnto K).map x = x ↔ x ∈ K := K.starProjection_eq_self_iff

end PathPrinting.Reflection
