module

public import PathPrinting.SlotMinimum
public import PathPrinting.Residual
public import PathPrinting.EdgeLaw
public import PathPrinting.Ground

@[expose] public section
noncomputable section

namespace PathPrinting.Slots

variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D]

lemma Layout.signal (L : Layout V Bool E D) (c : V → ℝ) (h J : ℝ)
    (hh : 0 < h) (hJ : 2 ≤ J) (hv : L.Valid c h) (hc : ∀ v, 0 ≤ c v)
    (F : E → ℝ) (hF : Flow.Electric L.G (L.pin true) (L.pin false) F) :
    0 ≤ ‖L.twoState h J (-1)‖^2 - h/(h+Flow.energy F) ∧
      ‖L.twoState h J (-1)‖^2 - h/(h+Flow.energy F) ≤ ‖L.twoState h J 1‖^2 := by
  obtain ⟨f, hf, hfv⟩ := L.two_pin_minimum c h J (-1) (le_of_lt hh) hJ hv
  obtain ⟨g, _, hgv⟩ := L.two_pin_minimum c h J 1 (le_of_lt hh) hJ hv
  have ht : 0 ≤ OnePin.clockTau J := le_trans (by positivity) (OnePin.clock_tau_bounds hJ).1
  have hs := Signal.signal_connected L.G (L.pin true) (L.pin false) c h
    (OnePin.clockTau J) F f g hh hF ht hc hf
  rw [hfv, hgv]
  exact hs

lemma Layout.signal_disconnected (L : Layout V Bool E D) (c : V → ℝ) (h J : ℝ)
    (hh : 0 < h) (hJ : 2 ≤ J) (hv : L.Valid c h) (hc : ∀ v, 0 ≤ c v)
    (hn : ¬ ∃ F, Flow.UnitFlow L.G (L.pin true) (L.pin false) F) :
    0 ≤ ‖L.twoState h J (-1)‖^2 ∧
      ‖L.twoState h J (-1)‖^2 ≤ ‖L.twoState h J 1‖^2 := by
  obtain ⟨f, hf, hfv⟩ := L.two_pin_minimum c h J (-1) (le_of_lt hh) hJ hv
  obtain ⟨g, _, hgv⟩ := L.two_pin_minimum c h J 1 (le_of_lt hh) hJ hv
  have ht : 0 ≤ OnePin.clockTau J := le_trans (by positivity) (OnePin.clock_tau_bounds hJ).1
  have hs := Signal.signal_disconnected L.G (L.pin true) (L.pin false) c (h/2)
    (OnePin.clockTau J) f g (by positivity) ht hc hn hf
  rw [hfv, hgv]
  exact hs

/-- The measured ideal two-pin state is close in event probability to the electric edge law. -/
theorem Layout.sample (L : Layout V Bool E D) (c : V → ℝ) (h J : ℝ)
    (hh : 0 < h) (hJ : 2 ≤ J) (hv : L.Valid c h) (hc : ∀ v, 0 ≤ c v)
    (F : E → ℝ) (hF : Flow.Electric L.G (L.pin true) (L.pin false) F)
    (S : Set (Option E)) :
    |Events.outcome (edgeTag Bool E D) (L.twoState h J (-1)) S - edgeLaw h F S| ≤
      2 * ‖L.twoState h J 1‖ := by
  obtain ⟨r, hrstat, _, hrval, hrgrad, _⟩ :=
    Signal.ground_connected L.G (L.pin true) (L.pin false) c h F hh hF
  let P := edgeProjector Bool E D
  let Q := L.vertexProjector h scale ∅
  let w := start E D scale (signs (-1))
  let u := L.lift h scale r
  let y := L.twoState h J (-1)
  let d := L.residual h scale (signs (-1)) r
  have hw : P.map w = w := start_fixed scale (signs (-1))
  have hu : Q.map u = u := (L.vertex_fixed h scale ∅ u).2 ⟨r, by simp, rfl⟩
  have hobj (g : V → ℝ) :
      Reflection.objective P w (L.lift h scale g) 0 =
        Signal.cost L.G (L.pin true) (L.pin false) c (h/2) 0 (-1) g / 2 := by
    change Reflection.objective (edgeProjector Bool E D) (start E D scale (signs (-1)))
      (L.lift h scale g) 0 = _
    rw [L.slot_objective c h scale 0 (signs (-1)) g (le_of_lt hh) hv]
    exact L.two_pin_cost c h 0 (-1) g
  have hmin : ∀ t, Q.map t = t →
      Reflection.objective P w u 0 ≤ Reflection.objective P w t 0 := by
    intro t ht
    obtain ⟨g, _, hgt⟩ := (L.vertex_fixed h scale ∅ t).1 ht
    rw [← hgt, hobj r, hobj g]
    have hg := Signal.ground_lower L.G (L.pin true) (L.pin false) c (h/2) 0 r g
      (by positivity) (by positivity) hc hrstat
    linarith
  have hbase : Reflection.objective P w u 0 = h/(h+Flow.energy F) := by
    rw [hobj r, hrval]
  have hy : y = (1-(1-1/J)) • w + (1-1/J) • Reflection.walk P Q y := by
    exact Reflection.average_resolvent P Q (1-1/J) w (clock_z hJ).1 (clock_z hJ).2
  have hdist := Reflection.residual_distance P Q w y u (1-1/J)
    (clock_z hJ).1 (clock_z hJ).2 hw hy hu hmin
  change ‖y-d‖^2 = ‖y‖^2 - Reflection.objective P w u 0 at hdist
  rw [hbase] at hdist
  have hsig := L.signal c h J hh hJ hv hc F hF
  have hdiff : ‖y-d‖ ≤ ‖L.twoState h J 1‖ := by
    change 0 ≤ ‖y‖^2 - h/(h+Flow.energy F) ∧
      ‖y‖^2 - h/(h+Flow.energy F) ≤ ‖L.twoState h J 1‖^2 at hsig
    nlinarith [norm_nonneg (y-d), norm_nonneg (L.twoState h J 1)]
  have hstart : ‖w‖ ≤ 1 := by
    have hs := start_norm_sq (E := E) (D := D) scale (signs (-1))
    simp only [scale_sq, Fintype.sum_bool, signs, Bool.false_eq_true, ite_false, ite_true] at hs
    norm_num at hs
    change ‖w‖ = 1 ∨ ‖w‖ = -1 at hs
    rcases hs with hs | hs <;> nlinarith [norm_nonneg w]
  have hy_norm : ‖y‖ ≤ 1 := le_trans
    (Reflection.average_norm_le P Q (1-1/J) w (clock_z hJ).1 (clock_z hJ).2) hstart
  have hd_sq : ‖d‖^2 = h/(h+Flow.energy F) := by
    have hb := hbase
    change ‖d‖^2 + 0 * ‖u‖^2 = h/(h+Flow.energy F) at hb
    simpa using hb
  have hd_norm : ‖d‖ ≤ 1 := by
    have he := Flow.energy_nonneg F
    have hp : 0 < h + Flow.energy F := by linarith
    have hb : h/(h+Flow.energy F) ≤ 1 := (div_le_one hp).2 (by linarith)
    nlinarith [norm_nonneg d]
  have herr := Events.outcome_error (edgeTag Bool E D) y d S hy_norm hd_norm
  have hlaw : Events.outcome (edgeTag Bool E D) d S = edgeLaw h F S :=
    L.outcome_edgeLaw h scale (signs (-1)) r F S scale_sq hh hrgrad
  rw [hlaw] at herr
  exact le_trans herr (mul_le_mul_of_nonneg_left hdiff (by norm_num))

end PathPrinting.Slots
