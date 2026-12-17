module

public import PathPrinting.LightSetup
public import PathPrinting.BallScale

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Kit
open SimpleGraph GraphFlow Balls Paid

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
  {c : V → ℕ} {d : ℕ} {A : Kit} {R : Rules} {M ε T r : ℝ}

/-- Every attempt in the preliminary search has its own plus calibration.
The cap on k also applies if no threshold is ever met. -/
def preliminary (A : Kit) (G : SimpleGraph V) (c : V → ℕ) (x y : V) :=
  (seek (fun j => (A.P.calibrate G c x y (2^j)).send Prod.snd)
    (A.P.levels+1) 0).send fun j => min (2+j+A.P.exponent) A.b.K

/-- A span supplies this contract only up to the profile radius. -/
def Local (A : Kit) (G : SimpleGraph V) (c : V → ℕ) (x y : V) (R : Rules)
    (d : ℕ) (T : ℝ) :=
  ∀ L : ℕ, 1 ≤ L → (L:ℝ) ≤ R.reach*d →
    Meets (A.P.calibrate G c x y L)
      (fun z => Tuned G x y c L A.P z.1 T ∧ Accurate G x y L (2*A.P.θ) z.2)
      T A.P.batchRisk

namespace Fits
variable (h : A.Fits R M ε)
include h

theorem batch_nonneg : 0 ≤ A.P.batchRisk := by
  have := h.precise.risk
  unfold Settings.batchRisk
  positivity

theorem initial (hT : 0 ≤ T) (hc : A.Local G c x y R d T) (hd : 0 < d)
    (hn : d ≤ A.b.n) (hr : IsResistance G x y r) (hl : R.γ*d ≤ r) (hu : r ≤ d) :
    Meets (A.preliminary G c x y) (A.Main R d)
      (((A.P.levels:ℝ)+1)*T) (((A.P.levels:ℝ)+1)*A.P.batchRisk) := by
  have hone : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hh : max 1 r ≤ d := max_le hone hu
  have hsize : 2*(d:ℝ) ≤ (2:ℝ)^A.P.levels := by
    exact_mod_cast (Nat.mul_le_mul_left 2 hn).trans h.levels
  have hcap : 2*max 1 r ≤ (2:ℝ)^A.P.levels := by linarith
  have he : 2*A.P.θ < 1/24 := by linarith [h.precise.small]
  have hread (j : ℕ) (hj : (2:ℝ)^j ≤ 4*max 1 r) :
      Meets ((A.P.calibrate G c x y (2^j)).send Prod.snd)
        (Accurate G x y ((2:ℝ)^j) (2*A.P.θ)) T A.P.batchRisk := by
    have hbound : ((2^j : ℕ):ℝ) ≤ R.reach*d := by
      push_cast
      exact hj.trans (mul_le_mul h.fixed.fit.reach hh (le_max_of_le_left (by norm_num))
        (by linarith [h.fixed.fit.reach]))
    apply (hc _ (Nat.one_le_pow _ _ (by decide)) hbound).send
    intro z hz
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hz.2
  apply (seek_spec hr he hT h.batch_nonneg hcap hread).send
  rintro j ⟨hj,hj'⟩
  have hmax : j ≤ 2+A.P.levels := by
    apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    rw [pow_add]
    linarith
  have hle : 2+j+A.P.exponent ≤ A.b.K := by rw [h.ceiling]; omega
  have hmain := main_scale hone h.fixed.fit.gamma hl hu hj hj'
  have heq : (2:ℝ)^(2+j+A.P.exponent) = 4*2^j/R.γ := by
    rw [h.dyadic,div_eq_mul_inv,← inv_pow,pow_add,pow_add]
    norm_num
  rw [← heq] at hmain
  rw [min_eq_left hle]
  exact ⟨hle,by exact_mod_cast hmain.1,hmain.2⟩

end Fits
end PathPrinting.Electrical.Kit
