module

public import PathPrinting.BornPad
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section
noncomputable section
namespace PathPrinting

variable {B : Type} [Fintype B]

def realKet (x : B → ℝ) : EuclideanSpace ℂ B :=
  WithLp.toLp 2 (fun b => (x b : ℂ))

omit [Fintype B] in
theorem realKet_apply (x : B → ℝ) (i : B) : realKet x i = (x i : ℂ) := rfl

def liftMap (L : (B → ℝ) →ₗ[ℝ] (B → ℝ)) :
    EuclideanSpace ℂ B →ₗ[ℂ] EuclideanSpace ℂ B where
  toFun z := WithLp.toLp 2 (fun i => Complex.mk
    (L (fun j => (z j).re) i) (L (fun j => (z j).im) i))
  map_add' x y := by
    ext i
    change Complex.mk (L (fun j => (x j + y j).re) i)
      (L (fun j => (x j + y j).im) i) =
      Complex.mk (L (fun j => (x j).re) i) (L (fun j => (x j).im) i) +
      Complex.mk (L (fun j => (y j).re) i) (L (fun j => (y j).im) i)
    simp only [Complex.add_re, Complex.add_im, ← Pi.add_def, map_add, Pi.add_apply]
    rfl
  map_smul' c x := by
    ext i
    simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, Complex.mul_re,
      Complex.mul_im]
    change Complex.mk (L (fun j => c.re * (x j).re - c.im * (x j).im) i)
        (L (fun j => c.re * (x j).im + c.im * (x j).re) i) = _
    simp only [show (fun j => c.re * (x j).re - c.im * (x j).im) =
        c.re • (fun j => (x j).re) - c.im • (fun j => (x j).im) by rfl,
      show (fun j => c.re * (x j).im + c.im * (x j).re) =
        c.re • (fun j => (x j).im) + c.im • (fun j => (x j).re) by rfl,
      map_sub, map_add, map_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

theorem liftMap_norm (L : (B → ℝ) →ₗ[ℝ] (B → ℝ))
    (h : ∀ x, (∑ i, (L x i)^2) = ∑ i, (x i)^2)
    (z : EuclideanSpace ℂ B) : ‖liftMap L z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq, Complex.sq_norm, Complex.normSq_apply,
    ← sq, liftMap, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.sum_add_distrib]
  rw [h, h]

def complexLift (L : (B → ℝ) →ₗ[ℝ] (B → ℝ))
    (h : ∀ x, (∑ i, (L x i)^2) = ∑ i, (x i)^2) :
    EuclideanSpace ℂ B ≃ₗᵢ[ℂ] EuclideanSpace ℂ B := by
  let f : EuclideanSpace ℂ B →ₗᵢ[ℂ] EuclideanSpace ℂ B :=
    ⟨liftMap L, liftMap_norm L h⟩
  exact LinearIsometryEquiv.ofSurjective f (LinearMap.surjective_of_injective f.injective)

theorem complexLift_real (L : (B → ℝ) →ₗ[ℝ] (B → ℝ))
    (h : ∀ x, (∑ i, (L x i)^2) = ∑ i, (x i)^2) (x : B → ℝ) :
    complexLift L h (realKet x) = realKet (L x) := by
  ext i
  simp [complexLift, liftMap, realKet]
  change Complex.mk (L x i) (L 0 i) = _
  simp
  apply Complex.ext <;> simp

omit [Fintype B] in
theorem realKet_sq (x : B → ℝ) (i : B) : ‖realKet x i‖^2 = (x i)^2 := by
  simp [realKet_apply]

end PathPrinting
