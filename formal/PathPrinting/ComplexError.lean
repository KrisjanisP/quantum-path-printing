module

public import PathPrinting.ComplexLift

@[expose] public section
noncomputable section
namespace PathPrinting

variable {I : Type} [Fintype I]

def liftOperator (L : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) :
    EuclideanSpace ℂ I →ₗ[ℂ] EuclideanSpace ℂ I :=
  liftMap
    { toFun := fun v i => L (WithLp.toLp 2 v) i
      map_add' := by
        intro x y
        ext i
        exact congrFun (congrArg (fun z => WithLp.ofLp z) (map_add L _ _)) i
      map_smul' := by
        intro c x
        ext i
        exact congrFun (congrArg (fun z => WithLp.ofLp z) (map_smul L c _)) i }

omit [Fintype I] in
theorem liftOperator_apply (L : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)
    (z : EuclideanSpace ℂ I) (i : I) :
    liftOperator L z i = Complex.mk
      (L (WithLp.toLp 2 (fun j => (z j).re)) i)
      (L (WithLp.toLp 2 (fun j => (z j).im)) i) := rfl

theorem liftOperator_error (F G : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I)
    {ε : ℝ} (h : ‖F - G‖ ≤ ε) (x : EuclideanSpace ℂ I) :
    ‖liftOperator F x - liftOperator G x‖ ≤ ε * ‖x‖ := by
  let a : EuclideanSpace ℝ I := WithLp.toLp 2 (fun j => (x j).re)
  let b : EuclideanSpace ℝ I := WithLp.toLp 2 (fun j => (x j).im)
  have ha := (F - G).le_opNorm a
  have hb := (F - G).le_opNorm b
  have he : 0 ≤ ε := (norm_nonneg _).trans h
  have ha' : ‖(F - G) a‖ ≤ ε * ‖a‖ :=
    ha.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have hb' : ‖(F - G) b‖ ≤ ε * ‖b‖ :=
    hb.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have hs : ‖liftOperator F x - liftOperator G x‖ ^ 2 =
      ‖(F - G) a‖ ^ 2 + ‖(F - G) b‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq,
      Complex.sq_norm, Complex.normSq_apply, PiLp.sub_apply, liftOperator_apply,
      Complex.sub_re, Complex.sub_im, sub_apply,
      ← sq, Finset.sum_add_distrib, Real.norm_eq_abs, sq_abs]
    rfl
  have hx : ‖x‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq,
      Complex.sq_norm, Complex.normSq_apply, ← sq, Finset.sum_add_distrib,
      Real.norm_eq_abs, sq_abs]
    rfl
  have ha2 := sq_le_sq₀ (norm_nonneg ((F - G) a)) (mul_nonneg he (norm_nonneg a)) |>.2 ha'
  have hb2 := sq_le_sq₀ (norm_nonneg ((F - G) b)) (mul_nonneg he (norm_nonneg b)) |>.2 hb'
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg he (norm_nonneg _))).mp
  calc
    _ = ‖(F - G) a‖ ^ 2 + ‖(F - G) b‖ ^ 2 := hs
    _ ≤ (ε * ‖a‖) ^ 2 + (ε * ‖b‖) ^ 2 := add_le_add ha2 hb2
    _ = ε ^ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by ring
    _ = (ε * ‖x‖) ^ 2 := by rw [← hx]; ring

end PathPrinting
