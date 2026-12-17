module

public import PathPrinting.ClockReuse
public import PathPrinting.GraphFlow
public import PathPrinting.SlotMinimum

@[expose] public section

noncomputable section

namespace PathPrinting.Slots

variable {V D : Type} [Fintype V] [Fintype D]

open scoped PathPrinting.GraphFlow

def Layout.oneReading {G : SimpleGraph V} (L : Layout V Unit G.edgeSet D)
    (H J : ℝ) (T : Set V) : ℝ :=
  ‖L.state H 1 (1-1/J) T (fun _ => 1)‖^2

/-- The actual one-slot state realizes a minimum with graph Dirichlet energy. -/
theorem Layout.oneReading_minimum {G : SimpleGraph V} (L : Layout V Unit G.edgeSet D)
    (c : V → ℝ) (H J : ℝ) (T : Set V) (hH : 0 ≤ H) (hJ : 2 ≤ J)
    (hv : L.Valid c H) (hor : GraphFlow.IsOrientation G L.G) :
    ∃ f, OnePin.Minimizer H (OnePin.clockTau J) c (PathEnergy.energy G) (L.pin ()) T f ∧
      L.oneReading H J T = OnePin.reading H (OnePin.clockTau J) c (PathEnergy.energy G) (L.pin ()) f := by
  have he : (fun g => Flow.energy (Flow.grad L.G g)) = PathEnergy.energy G := by
    funext g
    exact GraphFlow.grad_energy G L.G hor g
  obtain ⟨f, hf, hr⟩ := L.one_pin_minimum c H J T hH hJ hv
  rw [he] at hf hr
  exact ⟨f, hf, hr⟩

/-- Deterministic clock calibration and target classification for the actual one-slot states. -/
theorem Layout.component_calibration {G : SimpleGraph V} (L : Layout V Unit G.edgeSet D)
    (c : V → ℝ) (H : ℝ) (est : ℕ → ℝ) (hH : 1 ≤ H)
    (hc : ∀ v, 0 ≤ c v) (hm : 1 ≤ OnePin.mass c) (hv : L.Valid c H)
    (hor : GraphFlow.IsOrientation G L.G)
    (hradius : PathEnergy.RadiusBound G (L.pin ()) H)
    (hacc : ∀ i, |est i - L.oneReading H (Calibration.clock i) ∅| ≤ 1/512) :
    ∃ i, est i ≤ 1/128 ∧ (∀ j < i, 1/128 < est j) ∧
      H * OnePin.mass c ≤ (Calibration.clock i)^2 ∧
      (Calibration.clock i)^2 ≤ 1024 * H * OnePin.mass c ∧
      ∀ (T : Set V) (e : ℝ),
        |e - L.oneReading H (4 * Calibration.clock i) T| ≤ 1/512 →
        (e ≤ 1/8 ↔ T = ∅) := by
  classical
  have hex : ∀ i, ∃ f, OnePin.Minimizer H (OnePin.clockTau (Calibration.clock i)) c
      (PathEnergy.energy G) (L.pin ()) ∅ f ∧
      L.oneReading H (Calibration.clock i) ∅ = OnePin.reading H
        (OnePin.clockTau (Calibration.clock i)) c (PathEnergy.energy G) (L.pin ()) f := by
    intro i
    exact L.oneReading_minimum c H (Calibration.clock i) ∅ (by linarith)
      (Calibration.clock_ge_two i) hv hor
  choose fs hfs hreads using hex
  have hacc' : ∀ i, |est i - OnePin.reading H (OnePin.clockTau (Calibration.clock i)) c
      (PathEnergy.energy G) (L.pin ()) (fs i)| ≤ 1/512 := by
    intro i
    rw [← hreads i]
    exact hacc i
  obtain ⟨i, hi, hearlier, hlow, hupp, _⟩ :=
    Calibration.first_accepting_calibration G c H (L.pin ()) fs est hH hc hm hradius hfs hacc'
  refine ⟨i, hi, hearlier, hlow, hupp, ?_⟩
  intro T e he
  have hj : 2 ≤ Calibration.clock i := Calibration.clock_ge_two i
  obtain ⟨f, hf, hr⟩ := L.oneReading_minimum c H (4*Calibration.clock i) T
    (by linarith) (by linarith) hv hor
  rw [hr] at he
  exact PathEnergy.estimated_target_iff_empty G c (L.pin ()) T f H (Calibration.clock i) e
    hH hj hc hradius hlow hf he

/-- The actual two-slot plus state realizes the graph plus variational minimum. -/
theorem Layout.twoState_plus_minimum {G : SimpleGraph V} (L : Layout V Bool G.edgeSet D)
    (c : V → ℝ) (H J : ℝ) (hH : 0 ≤ H) (hJ : 2 ≤ J)
    (hv : L.Valid c H) (hor : GraphFlow.IsOrientation G L.G) :
    ∃ f, (∀ g, ClockReuse.plus G c (L.pin true) (L.pin false) H J f ≤
        ClockReuse.plus G c (L.pin true) (L.pin false) H J g) ∧
      ‖L.twoState H J 1‖^2 = ClockReuse.plus G c (L.pin true) (L.pin false) H J f := by
  have hcost (f : V → ℝ) :
      Signal.cost L.G (L.pin true) (L.pin false) c (H/2) (OnePin.clockTau J) 1 f / 2 =
        ClockReuse.plus G c (L.pin true) (L.pin false) H J f := by
    simp only [Signal.cost, ClockReuse.plus, OnePin.normSq, GraphFlow.grad_energy G L.G hor]
  obtain ⟨f, hf, he⟩ := L.two_pin_minimum c H J 1 hH hJ hv
  refine ⟨f, ?_, ?_⟩
  · intro g
    rw [← hcost f, ← hcost g]
    exact div_le_div_of_nonneg_right (hf g) (by norm_num)
  · rw [he, hcost f]

/-- A small actual two-slot plus reading bounds every eligible deletion probe. -/
theorem Layout.twoState_reuse {G K : SimpleGraph V} {D' : Type} [Fintype D']
    (L : Layout V Bool G.edgeSet D) (M : Layout V Bool K.edgeSet D')
    (c : V → ℝ) (H J θ h : ℝ) (hH : 0 < H) (hJ : 2 ≤ J)
    (hc : ∀ v, 0 ≤ c v) (hθ : θ ≤ 1/100)
    (hvL : L.Valid c H) (hvM : M.Valid c h)
    (horL : GraphFlow.IsOrientation G L.G) (horM : GraphFlow.IsOrientation K M.G)
    (hsmall : ‖L.twoState H J 1‖^2 ≤ θ)
    (hKG : K ≤ G) (hh : 0 < h) (hhH : h ≤ H)
    (ha : ClockReuse.Ball G (L.pin true) (M.pin true) H)
    (hb : ClockReuse.Ball G (L.pin true) (M.pin false) H) :
    ‖M.twoState h J 1‖^2 ≤ 4*θ := by
  obtain ⟨f, _, hf⟩ := L.twoState_plus_minimum c H J (le_of_lt hH) hJ hvL horL
  obtain ⟨g, hg, hr⟩ := M.twoState_plus_minimum c h J (le_of_lt hh) hJ hvM horM
  rw [hr]
  apply ClockReuse.minimum_bound G K c (L.pin true) (L.pin false) (M.pin true) (M.pin false)
    H J θ h f g hH hJ hc hθ ?_ hKG hh hhH ha hb hg
  rwa [← hf]

end PathPrinting.Slots
