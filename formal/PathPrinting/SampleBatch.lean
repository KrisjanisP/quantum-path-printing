module

public import PathPrinting.EdgeDraw
public import PathPrinting.EdgeMass
public import PathPrinting.BatchMarks
public import PathPrinting.Noncentral
public import PathPrinting.OccurrenceLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Slots MeasureTheory
open scoped GraphFlow

def quota (μ γ : ℝ) := μ*γ/16384

variable {V D : Type} [Fintype V] [Fintype D] {G : SimpleGraph V} {x y : V}
  {μ γ H ε δ : ℝ} {n k : ℕ}

def Counts (w : G.Walk x y) (q : ℝ) (n k : ℕ) (ω : ℕ → Option G.edgeSet) : Prop :=
  4*k ≤ (occurrences ω (costlyEdges w) n).card ∧
    4*(occurrences ω (noncentral w (q/1024)) n).card < k

local instance {E : Type} : MeasurableSpace (Option E) := ⊤

theorem law_batch {E : Type} [Fintype E] (ν : Measure (Option E)) [IsProbabilityMeasure ν]
    (M B : Finset E) (p u : ℝ)
    (hm : μ*γ/256 ≤ p) (hb : u ≤ 2*(μ*γ/16384/1024))
    (hM : |ν.real (some '' (↑M : Set E)) - p| ≤ ε)
    (hB : |ν.real (some '' (↑B : Set E)) - u| ≤ ε)
    (hq : 0 < quota μ γ) (he : ε ≤ quota μ γ/16) (hδ : 0 < δ)
    (hn : 1 ≤ quota μ γ*n) (hlog : Real.log (4/δ) ≤ 2*(n:ℝ)*(quota μ γ/16)^2)
    (hk : k = ⌈quota μ γ*n⌉₊) :
    (Measure.infinitePi (fun _ : ℕ => ν)).real
      {ω | ¬ (4*k ≤ (occurrences ω M n).card ∧ 4*(occurrences ω B n).card < k)} ≤ δ := by
  refine batch_failure (Measure.infinitePi (fun _ : ℕ => ν)) (fun i ω => ω i) M B
    _ _ (quota μ γ) δ ε n k (iid_indicator ν M) (iid_indicator ν B) hq hδ he ?_ ?_ hn hlog hk
  · unfold quota
    linarith only [hm,(abs_le.mp hM).1]
  · unfold quota
    linarith only [hb,(abs_le.mp hB).2]

/-- One finite-walk sampling law for both counts. In particular the
two sets of trial indices can overlap. No conditioning on non-null. -/
theorem sample_batch (L : Layout V Bool G.edgeSet D) (hor : IsOrientation G L.G)
    {w : G.Walk (L.pin true) (L.pin false)} (hw : Witness w μ) (hl : 0 < w.length)
    (hm : 0 < μ) (hg : 0 < γ) (hH : (w.length : ℝ) ≤ H) (hu : H ≤ 16*w.length/γ)
    (J a : ℕ) (hJ : 2 ≤ J) {c : V → ℝ} (hv : L.Valid c H) (hc : ∀ v, 0 ≤ c v)
    (herr : 2*‖L.twoState H J 1‖ + 2/(2:ℝ)^a ≤ ε)
    (he : ε ≤ quota μ γ/16) (hδ : 0 < δ) (hn : 1 ≤ quota μ γ*n)
    (hlog : Real.log (4/δ) ≤ 2*(n:ℝ)*(quota μ γ/16)^2)
    (hk : k = ⌈quota μ γ*n⌉₊) :
    (Measure.infinitePi (fun _ : ℕ => (L.edgeDraw J a hJ H).toMeasure)).real
      {ω | ¬ Counts w (quota μ γ) n k ω} ≤ δ := by
  have hp := w.isPath_of_length_eq_dist hw.1
  have hd : (0:ℝ) < w.length := by exact_mod_cast hl
  have hpos := hd.trans_le hH
  have hq : 0 < quota μ γ := by unfold quota; positivity
  obtain ⟨F,hF,hr⟩ := exists_electric_le_path G L.G hor w hp
  let M := costlyEdges w
  let B := noncentral w (quota μ γ/1024)
  have hmarks : μ*w.length ≤ M.card := hw.2 w ⟨.nil,.nil,by simp⟩
  obtain ⟨h₁,h₂⟩ := edge_mass hF hd hg hH hu hr M B hmarks
    (fun _ h => mark_current hor hp hl hF h) (noncentral_card w _ (by unfold quota; positivity))
  let ν := (L.edgeDraw J a hJ H).toMeasure
  exact law_batch ν M B _ _ h₁ h₂
    ((L.edgeDraw_error J a hJ hpos hv hc hF _).trans herr)
    ((L.edgeDraw_error J a hJ hpos hv hc hF _).trans herr) hq he hδ hn hlog hk

end PathPrinting.Electrical
