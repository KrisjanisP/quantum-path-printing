module

public import PathPrinting.PortalCall

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open SimpleGraph Locality Electrical Balls Inspection

theorem canopy_of_profiles {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V}
    {p : G.Walk s t} {D σ γ : ℝ} {f : Span p.length → V → ℝ} {P : Settings}
    {c : V → ℕ} {L : ℕ} (h : Profiles p D σ γ f) (I : Span p.length)
    (hD : 1 ≤ D) (hs : 0 < σ) (ht : 16*σ ≤ P.θ) (hp : Precision P)
    (hc : Capacity G c) (hl : 1 ≤ L) (hr : 4*(L:ℝ) ≤ D*I.len)
    (hcap : 4*D/P.θ * (p.length*OnePin.mass (Slots.cut G s (weight c))) ≤
      (Calibration.clock P.clocks)^2) : Canopy G P c L (f I) := by
  have hl' : (0:ℝ) < L := by exact_mod_cast hl
  refine ⟨h.range I, ?_, ?_⟩
  · calc
      PathEnergy.energy G (f I) ≤ σ/(D*I.len) := h.budget I
      _ ≤ σ/(4*(L:ℝ)) := div_le_div_of_nonneg_left hs.le (by positivity) hr
      _ ≤ (P.θ/16)/(4*(L:ℝ)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = P.θ/(64*L) := by rw [div_div, show (16:ℝ)*(4*(L:ℝ)) = 64*L by ring]
  · have hu := (h.uniform_cap hD I (weight c) hc.one hp.pos
      (by linarith [hp.small])).2
    calc
      load P c L (f I) ≤ 4*(D*I.len)/P.θ * OnePin.normSq (weight c) (f I) := by
        unfold load
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith) hp.pos.le)
          (OnePin.norm_nonneg _ _ (weight_nonneg _))
      _ = 4*D/P.θ * (I.len*OnePin.normSq (weight c) (f I)) := by ring
      _ ≤ _ := hu.trans hcap

theorem cover_of_profiles {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V}
    {p : G.Walk s t} {D σ γ : ℝ} {f : Span p.length → V → ℝ}
    (h : Profiles p D σ γ f) (I : Span p.length) (M : ℕ) (hM : (M:ℝ) ≤ D*I.len) :
    ∀ v, ClockReuse.Ball G (p.getVert I.left) v M → f I v = 1 := by
  rintro v ⟨q, hq, hl⟩
  exact h.ball I v ⟨q, hq, hl.trans hM⟩

end PathPrinting.Blocks.Portal
