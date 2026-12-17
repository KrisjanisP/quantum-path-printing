module

public import PathPrinting.CircuitInput
public import PathPrinting.FullState

@[expose] public section
noncomputable section
namespace PathPrinting.Comparison

open Slots
variable {I : Type} [Fintype I] {b k : ℕ}

/-- This linear identification is used with the sum of squares. A norm
on the function type itself would give the wrong register geometry. -/
def amplitudes (b k : ℕ) (I : Type) [Fintype I] :
    Wave b k (EuclideanSpace ℝ I) ≃ₗ[ℝ] (Ancillas b k × I → ℝ) where
  toFun x r := x r.1.1 r.1.2 r.2
  invFun v f j := WithLp.toLp 2 (fun i => v ((f,j),i))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem amplitudes_energy (x : Wave b k (EuclideanSpace ℝ I)) :
    (∑ i, (amplitudes b k I x i)^2) = energy x := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [energy,EuclideanSpace.real_norm_sq_eq]
  rfl

def registerMap (b k : ℕ) (z : ℝ) (U : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) :
    (Ancillas b k × I → ℝ) →ₗ[ℝ] (Ancillas b k × I → ℝ) :=
  (amplitudes b k I).conj (circuit b z U k)

theorem registerMap_energy (b k : ℕ) (z : ℝ)
    (U : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) (hu : ∀ v, ‖U v‖ = ‖v‖)
    (x : Ancillas b k × I → ℝ) :
    (∑ i, (registerMap b k z U x i)^2) = ∑ i, (x i)^2 := by
  simp only [registerMap,LinearEquiv.conj_apply_apply]
  rw [amplitudes_energy,circuit_energy _ _ _ hu,← amplitudes_energy,
    LinearEquiv.apply_symm_apply]

def input (b k : ℕ) (v : EuclideanSpace ℝ I) : Ancillas b k × I → ℝ :=
  amplitudes b k I (fresh b k blank v)

theorem input_apply (v : EuclideanSpace ℝ I) (r : Ancillas b k × I) :
    input b k v r = if r.1 = zeroAncillas b k then v r.2 else 0 := by
  rcases r with ⟨⟨f,j⟩,i⟩
  have hf : (∀ t, f t = false) ↔ f = fun _ => false := funext_iff.symm
  change fresh b k blank v f j i = _
  by_cases h : f = fun _ => false <;> by_cases hj : j = 0 <;>
    simp [fresh,blank,hf,h,hj,zeroAncillas]

theorem registerMap_input (b k : ℕ) (z : ℝ)
    (U : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) (v : EuclideanSpace ℝ I)
    (r : Ancillas b k × I) :
    registerMap b k z U (input b k v) r =
      run b z U (hadamard b) k blank r.1.1 r.1.2 v r.2 := by
  rw [registerMap,LinearEquiv.conj_apply_apply,input,LinearEquiv.symm_apply_apply]
  exact congrArg (fun y : EuclideanSpace ℝ I => y r.2)
    (circuit_fresh b z U k blank v r.1.1 r.1.2)

end PathPrinting.Comparison
