module

public import PathPrinting.BallCalls
public import PathPrinting.Probe
public import PathPrinting.Component

@[expose] public section
noncomputable section
namespace PathPrinting.Slots
open GraphFlow Schedule Confidence Paid MeasureTheory
open scoped GraphFlow

def Layout.estimateAt {V D : Type} [Fintype V] [Fintype D]
    {G : SimpleGraph V} (L : Layout V Bool G.edgeSet D) {K : ℕ}
    (i : Fin (K+1)) (a n : ℕ) (H : ℝ) : Paid ℝ :=
  (chargedRow (ProbabilityTheory.bernoulliMeasure true false
    ⟨L.probeP K a H (i,true), L.probeP_mem K a H (i,true)⟩)
    n (steps (tick i) a)).send (fun v => sampleMean bit n (Balls.pad false v))

theorem Layout.estimateAt_spec {V D : Type} [Fintype V] [Fintype D]
    {G : SimpleGraph V} (L : Layout V Bool G.edgeSet D) {K : ℕ}
    (i : Fin (K+1)) (a n : ℕ) {H θ η : ℝ} {c : V → ℝ}
    (hor : IsOrientation G L.G) (hv : L.Valid c H) (hc : ∀ v, 0 ≤ c v)
    (hh : 0 < H) (ht : 0 < θ) (hprec : 2/(2:ℝ)^a ≤ θ/8)
    (hn : 0 < n) (hη : 0 < η)
    (hlog : Real.log (2/η) ≤ 2*(n:ℝ)*(θ/8)^2) :
    Paid.Meets (L.estimateAt i a n H)
      (fun v => ‖L.twoState H (tick i) 1‖^2 ≤ 4*θ →
        Accurate G (L.pin true) (L.pin false) H (5*θ) v)
      ((n:ℝ)*steps (tick i) a) η := by
  classical
  have hj : 2 ≤ (tick i : ℝ) := by exact_mod_cast tick_ge i
  have hdet (v : ℝ) (ha : |v - L.probeQ K H (i,true)| ≤ θ/4)
      (hs : ‖L.twoState H (tick i) 1‖^2 ≤ 4*θ) :
      Accurate G (L.pin true) (L.pin false) H (5*θ) v := by
    have hm : |v - ‖L.twoState H (tick i) (-1)‖^2| ≤ θ/4 := by
      simpa [Layout.probeQ, probeSign, tick_cast] using ha
    constructor
    · intro R hR
      by_cases hr : G.Reachable (L.pin true) (L.pin false)
      · obtain ⟨w, hw, _⟩ := hr.exists_path_of_dist
        obtain ⟨F, hF, _⟩ := exists_electric_le_path G L.G hor w hw
        have he := electric_resistance L.G hor hR.2.1.distinct hF
        have hre : R = Flow.energy F :=
          le_antisymm (he.2.2 _ hR.2.1) (hR.2.2 _ he.2.1)
        have sig := L.signal c H (tick i) hh hj hv hc F hF
        rw [← hre] at sig
        have ha' := abs_le.mp hm
        apply abs_le.mpr
        constructor <;> linarith
      · have hx := resistanceGE_unreachable hr (show 0 < R+1 by linarith [hR.1])
        have := hR.2.2 (R+1) hx
        linarith
    · intro hr
      have hf : ¬ ∃ F, Flow.UnitFlow L.G (L.pin true) (L.pin false) F := by
        intro h
        exact hr ((unitFlow_iff_reachable G L.G hor _ _).1 h)
      have sig := L.signal_disconnected c H (tick i) hh hj hv hc hf
      have ha' := abs_le.mp hm
      apply abs_le.mpr
      constructor <;> linarith
  unfold Layout.estimateAt
  apply Paid.Meets.send
    (P := fun v => |sampleMean bit n (Balls.pad false v) - L.probeQ K H (i,true)| ≤ θ/4)
  · apply chargedRow_meets
    apply (measureReal_mono ?_).trans
      (trials_tail (L.probeP K a H (i,true)) (L.probeQ K H (i,true))
        (θ/8) (θ/8) η (L.probeP_mem K a H (i,true)) n hn (by positivity) hη
        (L.probe_bias K a H θ hprec (i,true)) hlog)
    intro ω h
    have he : sampleMean bit n (Balls.pad false (fun j : Fin n => ω j.val)) =
        sampleMean bit n ω := by
      unfold sampleMean
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      simp [bit, Balls.pad, Finset.mem_range.mp hj]
    simp only [Set.mem_ofPred_eq] at h ⊢
    rw [he] at h
    linarith
  · intro v hv hs
    exact hdet _ hv hs

end PathPrinting.Slots
