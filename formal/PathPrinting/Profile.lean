module

public import PathPrinting.Measurement
public import PathPrinting.LocalComponent

@[expose] public section

noncomputable section

namespace PathPrinting.Slots

open scoped PathPrinting.GraphFlow

variable {V D : Type} [Fintype V] [Fintype D]

/-- The actual plus state is bounded by the energy and mass of any pinned profile. -/
theorem Layout.profile_bound {G : SimpleGraph V} (L : Layout V Bool G.edgeSet D)
    (c f : V → ℝ) (h J : ℝ) (hh : 0 < h) (hJ : 2 ≤ J)
    (hc : ∀ v, 0 ≤ c v) (hv : L.Valid c h) (hor : GraphFlow.IsOrientation G L.G)
    (hx : f (L.pin true) = 1) (hy : f (L.pin false) = 1) :
    ‖L.twoState h J 1‖^2 ≤ h/4 * (PathEnergy.energy G f + 2 * OnePin.normSq c f / J^2) := by
  obtain ⟨g, hg, he⟩ := L.twoState_plus_minimum c h J (le_of_lt hh) hJ hv hor
  rw [he]
  have hm := hg f
  have hn := OnePin.norm_nonneg c f hc
  have ht := (OnePin.clock_tau_bounds hJ).2
  have ht' := mul_le_mul_of_nonneg_right ht hn
  have ht'' : OnePin.clockTau J * OnePin.normSq c f ≤ 2 * OnePin.normSq c f / J^2 := by
    convert ht' using 1; ring
  have hh' := mul_le_mul_of_nonneg_left ht'' (le_of_lt hh)
  calc
    _ ≤ ClockReuse.plus G c (L.pin true) (L.pin false) h J f := hm
    _ ≤ _ := by
      dsimp [ClockReuse.plus]
      rw [hx, hy]
      nlinarith

/-- The two displayed profile budgets ensure the plus reading is at most θ/4. -/
theorem Layout.profile_quarter {G : SimpleGraph V} (L : Layout V Bool G.edgeSet D)
    (c f : V → ℝ) (h J θ : ℝ) (hh : 0 < h) (hJ : 2 ≤ J)
    (hc : ∀ v, 0 ≤ c v) (hv : L.Valid c h) (hor : GraphFlow.IsOrientation G L.G)
    (hx : f (L.pin true) = 1) (hy : f (L.pin false) = 1) (hθ : 0 < θ)
    (he : PathEnergy.energy G f ≤ θ / (4*h))
    (hm : 4*h*OnePin.normSq c f ≤ θ*J^2) :
    ‖L.twoState h J 1‖^2 ≤ θ/4 := by
  have hp := L.profile_bound c f h J hh hJ hc hv hor hx hy
  have hj : 0 < J^2 := by positivity
  have henergy : h * PathEnergy.energy G f ≤ θ/4 := by
    have he' := (le_div_iff₀ (show 0 < 4*h by positivity)).1 he
    linarith
  have hmass : h * OnePin.normSq c f / J^2 ≤ θ/4 := by
    apply (div_le_iff₀ hj).2
    linarith
  have hmass' : h * (2 * OnePin.normSq c f / J^2) ≤ θ/2 := by
    convert (mul_le_mul_of_nonneg_left hmass (show (0:ℝ) ≤ 2 by norm_num)) using 1 <;> ring
  nlinarith

/-- The pin-component indicator gives a zero-energy profile in every deletion subgraph. -/
theorem Layout.component_indicator_bound {G K : SimpleGraph V} (L : Layout V Bool K.edgeSet D)
    (c : V → ℝ) (x : V) (h J : ℝ) (hh : 0 < h) (hJ : 2 ≤ J)
    (hc : ∀ v, 0 ≤ c v) (hv : L.Valid c h) (hor : GraphFlow.IsOrientation K L.G)
    (hKG : K ≤ G) (hx : G.Reachable x (L.pin true)) (hy : G.Reachable x (L.pin false)) :
    ‖L.twoState h J 1‖^2 ≤ h * OnePin.mass (cut G x c) / (2 * J^2) := by
  classical
  let f : V → ℝ := cut G x (fun _ => 1)
  have hft : f (L.pin true) = 1 := by simp [f, cut, hx]
  have hff : f (L.pin false) = 1 := by simp [f, cut, hy]
  have he : PathEnergy.energy K f = 0 := by
    have he1 : PathEnergy.energy G f = 0 := localEnergy_one G x
    have hm := ClockReuse.energy_mono K G f hKG
    have hn := PathEnergy.energy_nonneg K f
    linarith
  have hn : OnePin.normSq c f = OnePin.mass (cut G x c) := by
    simpa [f, OnePin.norm_one] using cut_norm G x c (fun _ => 1)
  have hb := L.profile_bound c f h J hh hJ hc hv hor hft hff
  rw [he, hn] at hb
  convert hb using 1; ring

end PathPrinting.Slots
