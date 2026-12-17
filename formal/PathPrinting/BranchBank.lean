module

public import PathPrinting.BranchHistory
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred.Press
variable {I A H B C V : Type} [Fintype I] [Fintype B]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (p : Press I A H B C V)

def unit (v : Bank I H) : Bank I H := ((‖v‖ : ℂ)⁻¹) • v

theorem unit_norm (v : Bank I H) (hv : v ≠ 0) : ‖unit v‖ = 1 := by
  rw [unit, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg v), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Measure the state after the query. A zero-weight history has no
normalized state and is assigned the padding outcome. -/
def measure (s : Option C) (u : Bank I H) : PMF B := by
  classical
  exact if hu : ‖u‖ = 1 then
    PMF.ofFintype (fun b => ENNReal.ofReal (‖p.operator s b u‖^2)) (by
      have he := p.conserve s u u
      have h := congrArg Complex.re he
      rw [Complex.re_sum] at h
      change (∑ b, RCLike.re (inner ℂ (p.operator s b u) (p.operator s b u))) =
        RCLike.re (inner ℂ u u) at h
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      simp only [inner_self_eq_norm_sq,hu,one_pow] at h
      rw [h, ENNReal.ofReal_one]) else PMF.pure p.pad

def kernel (o : I → A) (s : Option C) (v : Bank I H) : PMF B :=
  p.measure s (p.fetch o s (unit v))

theorem fetch_norm (o : I → A) (s : Option C) (v : Bank I H) : ‖p.fetch o s v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp [fetch,PiLp.norm_sq_eq_of_L2]

theorem kernel_apply (o : I → A) (s : Option C) (v : Bank I H) (hv : v ≠ 0) (b : B) :
    (p.kernel o s v) b = ENNReal.ofReal (‖p.operator s b (p.fetch o s (unit v))‖^2) := by
  rw [kernel,measure,dite_eq_left ((p.fetch_norm _ _ _).trans (unit_norm v hv)),PMF.ofFintype_apply]

theorem fetch_unit (o : I → A) (s : Option C) (v : Bank I H) :
    p.fetch o s (unit v) = ((‖v‖ : ℂ)⁻¹) • p.fetch o s v := by
  ext i
  change p.action s (o i) (((‖v‖ : ℂ)⁻¹) • v i) =
    ((‖v‖ : ℂ)⁻¹) • p.action s (o i) (v i)
  exact map_smul (p.action s (o i)) _ _

theorem kernel_mass (o : I → A) (s : Option C) (v : Bank I H) (b : B) :
    ENNReal.ofReal (‖v‖^2) * (p.kernel o s v) b =
      ENNReal.ofReal (‖p.operator s b (p.fetch o s v)‖^2) := by
  by_cases hv : v = 0
  · subst v
    have hf : p.fetch o s 0 = 0 := by
      ext i
      simp [fetch]
    simp [hf]
  · rw [p.kernel_apply o s v hv b, p.fetch_unit, map_smul, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg v), ← ENNReal.ofReal_mul (sq_nonneg ‖v‖),
      ← mul_pow, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv), one_mul]

end PathPrinting.Deferred.Press
