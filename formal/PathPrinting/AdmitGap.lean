module

public import PathPrinting.LightBudget

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow

theorem admission_gap {d H γ ζ : ℝ} (hd : 0 < d) (hg : 0 < γ)
    (hz : 0 < ζ) (hz' : ζ < 1) (hl : d ≤ H) (hu : H ≤ 16*d/γ) :
    H/(H+d) + γ*ζ/64 ≤ H/(H+(1-ζ)*d) := by
  have hH : 0 < H := lt_of_lt_of_le hd hl
  have ht : 0 < (1-ζ)*d := mul_pos (by linarith) hd
  have hA : 0 < H+d := by positivity
  have hB : 0 < H+(1-ζ)*d := by positivity
  have hcap : γ*H ≤ 16*d := by
    nlinarith [(le_div_iff₀ hg).mp hu]
  have hBcap : H+(1-ζ)*d ≤ 2*H := by
    have := mul_nonneg hz.le hd.le
    nlinarith
  have hAcap : H+d ≤ 2*H := by linarith
  have hprod : (H+d)*(H+(1-ζ)*d) ≤ 4*H*H := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hAcap) hB.le,
      mul_nonneg (sub_nonneg.mpr hBcap) hH.le]
  have hnum : γ*ζ/64 * (4*H*H) ≤ H*(ζ*d) := by
    have := mul_nonneg (sub_nonneg.mpr hcap) (mul_nonneg hz.le hH.le)
    nlinarith
  have hbound : γ*ζ/64 ≤ H*(ζ*d)/((H+d)*(H+(1-ζ)*d)) := by
    apply (le_div_iff₀ (mul_pos hA hB)).2
    exact (mul_le_mul_of_nonneg_left hprod (by positivity)).trans hnum
  have hid : H/(H+(1-ζ)*d) - H/(H+d) =
      H*(ζ*d)/((H+d)*(H+(1-ζ)*d)) := by
    field_simp
    ring
  linarith

theorem admission_near {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
    {H d γ ζ ε a : ℝ} (hxy : x ≠ y) (hd : 0 < d) (hg : 0 < γ)
    (hz : 0 < ζ) (hz' : ζ < 1) (hl : d ≤ H) (hu : H ≤ 16*d/γ)
    (he : 4*ε < γ*ζ/64) (ha : GraphFlow.Accurate G x y H ε a)
    (hc : a ≤ H/(H+d)+3*ε) :
    GraphFlow.ResistanceGE G x y ((1-ζ)*d) := by
  have hH : 0 < H := lt_of_lt_of_le hd hl
  have hR : 0 < (1-ζ)*d := mul_pos (by linarith) hd
  have hgap := admission_gap hd hg hz hz' hl hu
  have hsignal : a+ε < H/(H+(1-ζ)*d) := by linarith
  obtain ⟨L,hL,u,hu₁,hu₂⟩ := ha.strict hH hxy hR hsignal
  exact ⟨u,hu₁,(mul_le_mul_of_nonneg_right hL.le
    (PathEnergy.energy_nonneg G u)).trans hu₂⟩

end PathPrinting.Electrical
