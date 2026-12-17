module

public import PathPrinting.Schedule
public import PathPrinting.Profile
public import PathPrinting.Decisions
public import PathPrinting.TreeCurrent
public import PathPrinting.Batch

@[expose] public section

noncomputable section

namespace PathPrinting.Slots

open PathPrinting.Schedule
open scoped PathPrinting.GraphFlow

variable {V D : Type} [Fintype V] [Fintype D]

def probeSign (b : Bool) : ℝ := if b then -1 else 1

def Layout.probeP {G : SimpleGraph V} (L : Layout V Bool G.edgeSet D)
    (K a : ℕ) (h : ℝ) (i : Index K) : ℝ :=
  ‖L.finiteState (precisionBits (tick i.1) a) (precisionStages (tick i.1) a)
    h scale (1-1/(tick i.1 : ℝ)) ∅ (signs (probeSign i.2))‖^2

def Layout.probeQ {G : SimpleGraph V} (L : Layout V Bool G.edgeSet D)
    (K : ℕ) (h : ℝ) (i : Index K) : ℝ :=
  ‖L.twoState h (Calibration.clock i.1) (probeSign i.2)‖^2

lemma probeSign_eq (b : Bool) : probeSign b = 1 ∨ probeSign b = -1 := by
  cases b <;> simp [probeSign]

lemma Layout.probeP_mem {G : SimpleGraph V} (L : Layout V Bool G.edgeSet D)
    (K a : ℕ) (h : ℝ) (i : Index K) : L.probeP K a h i ∈ Set.Icc 0 1 := by
  have hj : (2:ℝ) ≤ tick i.1 := by exact_mod_cast tick_ge i.1
  have hs := signs_norm_le (E := G.edgeSet) (D := D) (probeSign i.2) (probeSign_eq i.2)
  have hn := L.finiteState_norm_le (precisionBits (tick i.1) a) (precisionStages (tick i.1) a)
    h scale (1-1/(tick i.1 : ℝ)) ∅ (signs (probeSign i.2))
    (le_of_lt (clock_z hj).1) (le_of_lt (clock_z hj).2) hs
  constructor
  · exact sq_nonneg _
  · dsimp [Layout.probeP]
    nlinarith [norm_nonneg (L.finiteState (precisionBits (tick i.1) a)
      (precisionStages (tick i.1) a) h scale (1-1/(tick i.1 : ℝ)) ∅ (signs (probeSign i.2)))]

lemma Layout.probe_bias {G : SimpleGraph V} (L : Layout V Bool G.edgeSet D)
    (K a : ℕ) (h θ : ℝ) (hprec : 2/(2:ℝ)^a ≤ θ/8) :
    ∀ i, |L.probeP K a h i - L.probeQ K h i| ≤ θ/8 := by
  intro i
  have hj : (2:ℝ) ≤ tick i.1 := by exact_mod_cast tick_ge i.1
  have he := L.finiteTwoState_sq_error (precisionBits (tick i.1) a)
    (precisionStages (tick i.1) a) h (tick i.1) (probeSign i.2) hj (probeSign_eq i.2)
  have hd := precision_delta (tick i.1) a (tick_ge i.1)
  dsimp [Layout.probeP, Layout.probeQ]
  rw [← tick_cast]
  simp only [div_eq_mul_inv] at *
  linarith

/-- Finite calibration succeeds and the selected fresh minus probe has the stated guarantees. -/
def Layout.ProbeSuccess {G : SimpleGraph V} (L : Layout V Bool G.edgeSet D)
    (K a : ℕ) (h θ : ℝ) (est : Index K → ℝ) : Prop :=
  ∃ i : Fin (K+1), first est (θ/2) = some i ∧
    ‖L.twoState h (Calibration.clock i) 1‖^2 ≤ θ ∧
    (∀ F : G.edgeSet → ℝ, Flow.Electric L.G (L.pin true) (L.pin false) F →
      |est (i,true) - h/(h+Flow.energy F)| ≤ 2*θ) ∧
    ((¬ G.Reachable (L.pin true) (L.pin false)) → |est (i,true)| ≤ 2*θ) ∧
    (∀ (S : Set (Option G.edgeSet)) (F : G.edgeSet → ℝ),
      Flow.Electric L.G (L.pin true) (L.pin false) F →
      |Events.outcome (edgeTag Bool G.edgeSet D)
        (L.finiteMinus (precisionBits (tick i) a) (precisionStages (tick i) a) h (tick i)) S -
          edgeLaw h F S| ≤ 2*Real.sqrt θ + 2/(2:ℝ)^a)

/-- Simultaneous accurate estimates imply success of the first accepted clock. -/
theorem Layout.probe_success {G : SimpleGraph V} (L : Layout V Bool G.edgeSet D)
    (K a : ℕ) (c f : V → ℝ) (h θ : ℝ) (est : Index K → ℝ)
    (hh : 0 < h) (hθ : 0 < θ) (hc : ∀ v, 0 ≤ c v)
    (hv : L.Valid c h) (hor : GraphFlow.IsOrientation G L.G)
    (hx : f (L.pin true) = 1) (hy : f (L.pin false) = 1)
    (henergy : PathEnergy.energy G f ≤ θ/(4*h))
    (hmass : 4*h*OnePin.normSq c f ≤ θ*(Calibration.clock K)^2)
    (hacc : ∀ i, |est i - L.probeQ K h i| ≤ θ/4) :
    L.ProbeSuccess K a h θ est := by
  let last : Fin (K+1) := ⟨K, Nat.lt_succ_self K⟩
  have hl := L.profile_quarter c f h (Calibration.clock K) θ hh (Calibration.clock_ge_two K)
    hc hv hor hx hy hθ henergy hmass
  have hlacc := (abs_le.mp (hacc (last,false))).2
  have hlast : est (last,false) ≤ θ/2 := by
    dsimp [Layout.probeQ, probeSign, last] at hlacc
    linarith
  obtain ⟨i, _, hfirst, hi⟩ := first_some est (θ/2) last hlast
  have hiacc := (abs_le.mp (hacc (i,false))).1
  have hplus : ‖L.twoState h (Calibration.clock i) 1‖^2 ≤ θ := by
    dsimp [Layout.probeQ, probeSign] at hiacc
    linarith
  have hj : 2 ≤ Calibration.clock i := Calibration.clock_ge_two i
  have hminus : |est (i,true) - ‖L.twoState h (Calibration.clock i) (-1)‖^2| ≤ θ/4 := by
    simpa [Layout.probeQ, probeSign] using hacc (i,true)
  refine ⟨i, hfirst, hplus, ?_, ?_, ?_⟩
  · intro F hF
    have hs := L.signal c h (Calibration.clock i) hh hj hv hc F hF
    have ha := abs_le.mp hminus
    apply abs_le.mpr
    constructor <;> linarith
  · intro hnot
    have hn : ¬ ∃ F, Flow.UnitFlow L.G (L.pin true) (L.pin false) F := by
      intro hf
      exact hnot ((GraphFlow.unitFlow_iff_reachable G L.G hor _ _).1 hf)
    have hs := L.signal_disconnected c h (Calibration.clock i) hh hj hv hc hn
    have ha := abs_le.mp hminus
    apply abs_le.mpr
    constructor <;> linarith
  · intro S F hF
    have hs := L.precision_finiteMinus_sample (tick i) a (tick_ge i) c h hh hv hc F hF S
    have hsqrt : ‖L.twoState h (Calibration.clock i) 1‖ ≤ Real.sqrt θ := by
      have hp := Real.sq_sqrt (le_of_lt hθ)
      nlinarith [norm_nonneg (L.twoState h (Calibration.clock i) 1), Real.sqrt_nonneg θ]
    rw [tick_cast] at hs ⊢
    linarith

/-- The probability of failure under the independent finite-probe trial table. -/
theorem Layout.probe_batch_failure {G : SimpleGraph V} (L : Layout V Bool G.edgeSet D)
    (K a n : ℕ) (c f : V → ℝ) (h θ η : ℝ)
    (hh : 0 < h) (hθ : 0 < θ) (hc : ∀ v, 0 ≤ c v)
    (hv : L.Valid c h) (hor : GraphFlow.IsOrientation G L.G)
    (hx : f (L.pin true) = 1) (hy : f (L.pin false) = 1)
    (henergy : PathEnergy.energy G f ≤ θ/(4*h))
    (hmass : 4*h*OnePin.normSq c f ≤ θ*(Calibration.clock K)^2)
    (hprec : 2/(2:ℝ)^a ≤ θ/8) (hn : 0 < n) (hη : 0 < η)
    (hlog : Real.log (2/η) ≤ 2*(n:ℝ)*(θ/8)^2) :
    (Confidence.batch (L.probeP K a h) (L.probeP_mem K a h)).real
      {ω | ¬ L.ProbeSuccess K a h θ (Confidence.estimate n ω)} ≤
        Fintype.card (Index K) * η := by
  apply Confidence.batch_spec (L.probeP K a h) (L.probeQ K h) (L.probeP_mem K a h)
    (θ/8) (θ/8) η n hn (by positivity) hη (L.probe_bias K a h θ hprec) hlog
  intro est hacc
  apply L.probe_success K a c f h θ est hh hθ hc hv hor hx hy henergy hmass
  intro i
  have hi := hacc i
  linarith

end PathPrinting.Slots
