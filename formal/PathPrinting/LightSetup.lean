module

public import PathPrinting.LightReady

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Kit
open SimpleGraph GraphFlow Balls

structure Main (A : Kit) (R : Rules) (d k : ℕ) : Prop where
  max : k ≤ A.b.K
  lower : d ≤ 2^k
  upper : (2:ℝ)^k ≤ 16*d/R.γ

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {x y : V}
  {p : D.Walk x y} {A : Kit} {R : Rules} {M ε T : ℝ} {k d : ℕ}

namespace Fits
variable (h : A.Fits R M ε)
include h

theorem radius (hm : A.Main R d k) : (A.heightCap k : ℝ) ≤ R.reach*d := by
  have hg := h.fixed.fit.gamma
  have hid : (2:ℝ)^A.P.exponent = 1/R.γ := by
    rw [h.dyadic,one_div,← inv_pow]
    norm_num
  unfold heightCap
  push_cast
  rw [pow_add,pow_add,hid]
  calc
    _ ≤ (2:ℝ)^10 * (16*d/R.γ) * (1/R.γ) := by gcongr; exact hm.upper
    _ = _ := by unfold Rules.reach; ring

omit [Fintype V] in
theorem configured (c : V → ℕ) (i : Fin (A.P.clocks+1)) (hn : p.length ≤ A.b.n)
    (hl : 0 < p.length) (hm : A.Main R p.length k) :
    (A.dial c k i).Configured p R (A.heightCap k) (A.batch k) A.δ := by
  have hk := hm.max
  have ht := h.angle
  have hd := h.draw
  refine ⟨h.noise.budget h.fixed (Nat.succ_le_succ hk) ht hd h.error h.tail,
    hn,hl,hm.lower,hm.upper,?_,Dial.exponent_scale k A.P.exponent,?_,?_,?_,
    h.positive,h.count,h.batch_log,h.repeats,h.run_log⟩
  · exact Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 10+k+A.P.exponent by omega)
  · change 4*(5*A.P.θ) ≤ _
    linarith only [ht,h.noise.balance]
  · change 4*Real.sqrt A.P.θ+A.P.θ/8+5*A.P.θ ≤ _
    linarith only [ht,hd,h.noise.edge]
  · change 4*Real.sqrt A.P.θ+A.P.θ/8+5*A.P.θ < _
    linarith only [ht,hd,h.noise.small]

theorem install (hDG : D ≤ G) (hp : p.length = D.dist x y)
    (hr : Locality.Resists p R.γ) (hm : A.Main R p.length k)
    {c : V → ℕ} {i : Fin (A.P.clocks+1)}
    (hc : Tuned G x y c (A.heightCap k) A.P i T) :
    (A.dial c k i).Installed G p R (A.heightCap k) T := by
  refine ⟨hc,hDG,hp,hr,?_,?_,?_,h.dyadic,?_⟩
  · exact Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ 10+k+A.P.exponent by omega)
  · change 2*p.length ≤ 2^(k+1)
    rw [pow_succ',mul_le_mul_iff_right₀ (by decide : 0 < (2:ℕ))]
    exact hm.lower
  · change 5*A.P.θ < _
    linarith only [h.angle,h.noise.small,h.precise.pos]
  · rw [h.dyadic]
    exact Dial.real_scale p.length k A.P.exponent hm.lower

end Fits
end PathPrinting.Electrical.Kit
