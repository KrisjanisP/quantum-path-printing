module

public import PathPrinting.ComplexError
public import PathPrinting.QubitReadout

@[expose] public section
noncomputable section
namespace PathPrinting.Comparison

open Slots
variable {I B : Type} [Fintype I] [Fintype B] {b k : ℕ}
  (e : Ancillas b k × I ↪ B)

/-- Encode an arbitrary complex slot vector, with the comparison and
flags zero and no amplitude on spare bit strings. -/
def putZero (x : EuclideanSpace ℂ I) : EuclideanSpace ℂ B :=
  WithLp.toLp 2 (Function.extend e
    (fun r => if r.1 = zeroAncillas b k then x r.2 else 0) (fun _ => 0))

omit [Fintype B] [Fintype I] in
theorem putZero_apply (x : EuclideanSpace ℂ I) (r : Ancillas b k × I) :
    putZero e x (e r) = if r.1 = zeroAncillas b k then x r.2 else 0 := by
  simp [putZero,e.injective.extend_apply]

omit [Fintype B] [Fintype I] in
theorem putZero_off (x : EuclideanSpace ℂ I) (i : B) (hi : ¬∃ r, e r = i) :
    putZero e x i = 0 := by
  simp [putZero,Function.extend_apply' _ _ _ hi]

theorem putZero_norm (x : EuclideanSpace ℂ I) : ‖putZero e x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  have h : (∑ r, ‖putZero e x (e r)‖^2) = ∑ i, ‖putZero e x i‖^2 := by
    apply Fintype.sum_of_injective e e.injective
    · intro i hi
      simp [putZero_off e x i hi]
    · intro r
      rfl
  rw [← h,Fintype.sum_prod_type]
  simp [putZero_apply,apply_ite,Finset.sum_ite_irrel]

/-- Restriction, without renormalizing after the projection. -/
def takeZero (y : EuclideanSpace ℂ B) : EuclideanSpace ℂ I :=
  WithLp.toLp 2 (fun i => y (e (zeroAncillas b k,i)))

variable (z : ℝ) (U : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)
  (hu : ∀ v, ‖U v‖ = ‖v‖)

def paddedCircuit (hu : ∀ v, ‖U v‖ = ‖v‖) :
    EuclideanSpace ℂ B ≃ₗᵢ[ℂ] EuclideanSpace ℂ B :=
  complexLift (padMap e (registerMap b k z U))
    (padMap_energy e _ (registerMap_energy _ _ _ _ hu))

def realBlock (b k : ℕ) := run b z U (hadamard b) k blank (fun _ => false) 0

omit [Fintype B] in
private theorem component_input (x : EuclideanSpace ℂ I) (f : ℂ → ℝ) (hf : f 0 = 0) :
    (fun j => f (putZero e x j)) ∘ e =
      input b k (WithLp.toLp 2 (fun i => f (x i))) := by
  funext r
  rw [Function.comp_apply, putZero_apply, input_apply]
  split <;> simp [hf]

include hu in
theorem zero_block_apply (x : EuclideanSpace ℂ I) :
    takeZero e (paddedCircuit e z U hu (putZero e x)) =
      liftOperator (realBlock z U b k) x := by
  ext i
  change Complex.mk
    (padMap e (registerMap b k z U) (fun j => (putZero e x j).re) (e (zeroAncillas b k,i)))
    (padMap e (registerMap b k z U) (fun j => (putZero e x j).im) (e (zeroAncillas b k,i))) = _
  rw [padMap_apply,padMap_apply,component_input e x Complex.re rfl,
    component_input e x Complex.im rfl,registerMap_input,registerMap_input]
  rfl

end PathPrinting.Comparison
