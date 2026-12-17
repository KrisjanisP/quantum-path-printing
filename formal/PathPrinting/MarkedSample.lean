module

public import PathPrinting.Precision
public import PathPrinting.Count

@[expose] public section
noncomputable section

namespace PathPrinting.Slots

open scoped PathPrinting.GraphFlow

/-- The edge law assigns the stated mass to any set carrying the indicated
fraction of the flow energy. -/
theorem edgeLaw_marked_lower {E : Type} [Fintype E] (F : E → ℝ)
    (γ ℓ h β : ℝ) (M : Finset E)
    (hμ : 0 < Flow.energy F) (hγ : 0 < γ) (hℓ : 0 < ℓ)
    (hlower : γ*ℓ ≤ Flow.energy F) (hupper : Flow.energy F ≤ ℓ)
    (hscale : ℓ ≤ h) (hscale' : h ≤ 16*ℓ/γ) (hβ : 0 < β)
    (hm : β/4 ≤ ∑ e ∈ M, (F e)^2 / Flow.energy F) :
    β*γ^2/256 ≤ edgeLaw h F (some '' (↑M : Set E)) := by
  classical
  let μ := Flow.energy F
  let T : ℝ := ∑ e ∈ M, (F e)^2
  have hh : 0 < h := by linarith
  have hsum : β*μ/4 ≤ T := by
    have hm' : β/4 ≤ T/μ := by simpa [T, μ, Finset.sum_div] using hm
    have := (le_div_iff₀ hμ).1 hm'
    nlinarith
  have ht : 0 ≤ T := Finset.sum_nonneg (fun e _ => sq_nonneg (F e))
  have hd : 0 < (h+μ)^2 := sq_pos_of_pos (by linarith)
  have hcoeff1 : 1/(4*h) ≤ h/(h+μ)^2 := by
    apply (div_le_div_iff₀ (by positivity : 0 < 4*h) hd).2
    have hc : μ ≤ h := le_trans hupper hscale
    nlinarith [sq_nonneg (h-μ), mul_nonneg (by linarith : 0 ≤ h-μ) (by linarith : 0 ≤ 3*h+μ)]
  have hcoeff2 : γ/(64*ℓ) ≤ 1/(4*h) := by
    apply (div_le_div_iff₀ (by positivity : 0 < 64*ℓ) (by positivity : 0 < 4*h)).2
    have hh' := (le_div_iff₀ hγ).1 hscale'
    nlinarith
  have hcoeff : γ/(64*ℓ) ≤ h/(h+μ)^2 := le_trans hcoeff2 hcoeff1
  have hmass : β*γ*ℓ/4 ≤ T := by
    nlinarith [mul_nonneg (le_of_lt hβ) (sub_nonneg.mpr hlower)]
  have hcalc : β*γ^2/256 ≤ (γ/(64*ℓ))*T := by
    have h := mul_le_mul_of_nonneg_left hmass (show 0 ≤ γ/(64*ℓ) by positivity)
    have he : (γ/(64*ℓ))*(β*γ*ℓ/4) = β*γ^2/256 := by field_simp; ring
    linarith
  have hfinal := mul_le_mul_of_nonneg_right hcoeff ht
  rw [edgeLaw_finset]
  exact le_trans hcalc hfinal

variable {V D : Type} [Fintype V] [Fintype D]

theorem Layout.sample_promised_marks {G : SimpleGraph V} (L : Layout V Bool G.edgeSet D)
    (hor : GraphFlow.IsOrientation G L.G) {s t : V} (p : G.Walk s t) (hp : p.IsPath)
    (β : ℝ) (hβ : 0 < β) (H : GraphFlow.HereditaryMarkedCount G L.G p β)
    (w : G.Walk (L.pin true) (L.pin false)) (hw : w.IsSubwalk p) (hpos : 0 < w.length)
    (γ h : ℝ) (hγ : 0 < γ) (hfactor : γ * Flow.lengthFactor β ≤ 1)
    (hscale : (w.length : ℝ) ≤ h) (hscale' : h ≤ 16*(w.length : ℝ)/γ)
    (J a : ℕ) (hJ : 2 ≤ J) (c : V → ℝ) (hv : L.Valid c h) (hc : ∀ v, 0 ≤ c v) :
    β*γ^2/256 - 2*‖L.twoState h J 1‖ - 2/(2:ℝ)^a ≤
      Events.outcome (edgeTag Bool G.edgeSet D)
        (L.finiteMinus (precisionBits J a) (precisionStages J a) h J)
        (some '' (↑(GraphFlow.marks L.G w) : Set G.edgeSet)) := by
  classical
  have hpath := SimpleGraph.Walk.isPath_of_isSubwalk hw hp
  have hne' : ∀ {x y : V} (q : G.Walk x y), q.IsPath → 0 < q.length → x ≠ y := by
    intro x y q hq hqpos he
    subst y
    have hz := (SimpleGraph.Walk.isPath_iff_nil.mp hq).length_eq_zero
    omega
  have hne : L.pin true ≠ L.pin false := hne' w hpath hpos
  obtain ⟨_, hcount⟩ := GraphFlow.counting_expensive_deletions L.G hor p hp hβ H
  obtain ⟨F, hF, hm, hratio⟩ := hcount w hw hpos
  have hμ := Flow.energy_pos hF.1 hne
  have hlen : (0:ℝ) < w.length := by exact_mod_cast hpos
  obtain ⟨g, hg, hglen, _, _⟩ := GraphFlow.exists_path_flow G L.G hor w hpath
  have hupper : Flow.energy F ≤ (w.length : ℝ) := by
    have hr := Flow.residual_identity hF hg
    have hn := Flow.energy_nonneg (fun e => g e - F e)
    linarith
  have hfac : 0 < Flow.lengthFactor β := by linarith [Flow.lengthFactor_ge hβ]
  have hbound : (w.length : ℝ) ≤ Flow.lengthFactor β * Flow.energy F := by
    have hr := (div_le_iff₀ hμ).1 hratio
    exact hr
  have hlower : γ*(w.length : ℝ) ≤ Flow.energy F := by
    nlinarith [mul_nonneg (le_of_lt hγ) (sub_nonneg.mpr hbound),
      mul_nonneg (le_of_lt hμ) (sub_nonneg.mpr hfactor)]
  have hh : 0 < h := by linarith
  have he := edgeLaw_marked_lower F γ (w.length : ℝ) h β (GraphFlow.marks L.G w)
    hμ hγ hlen hlower hupper hscale hscale' hβ hm
  have hs := L.precision_finiteMinus_sample J a hJ c h hh hv hc F hF
    (some '' (↑(GraphFlow.marks L.G w) : Set G.edgeSet))
  have ha := (abs_le.mp hs).1
  linarith

end PathPrinting.Slots
