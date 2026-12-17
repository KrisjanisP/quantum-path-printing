module

public import PathPrinting.BallDraw
public import PathPrinting.Draws
public import PathPrinting.Decay

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph GraphFlow Slots MeasureTheory
open scoped GraphFlow

variable {V D : Type} [Fintype V] [Fintype D] {G : SimpleGraph V} {s t : V}
  {p : G.Walk s t} {b A i j : ℕ} {α γ H ε δ : ℝ}

def trialCount (γ δ : ℝ) := Confidence.repeats (γ^2/512) δ

/-- Except on a set of sample streams of mass at most δ, *all* sound
responses on the first n draws work, even if they depend on the stream.
The costs and probabilities of inaccurate responses are separate. -/
theorem Window.trials [MeasurableSpace (Option G.edgeSet)]
    [MeasurableSingletonClass (Option G.edgeSet)]
    (L : Layout V Bool G.edgeSet D) (hor : IsOrientation G L.G)
    (W : Window p b A α i j (L.pin true) (L.pin false))
    (S : Scale γ ((j-i : ℕ):ℝ) H) (hu : γ ≤ threshold b A α)
    (J a : ℕ) (hJ : 2 ≤ J) {c : V → ℝ} (hv : L.Valid c H) (hc : ∀ v, 0 ≤ c v)
    (tol : Tolerance α γ ε) (herr : 2*‖L.twoState H J 1‖ + 2/(2:ℝ)^a ≤ ε)
    (room : Room G (L.pin true) c H J) (hδ : 0 < δ) {n : ℕ} (hn : trialCount γ δ ≤ n) :
    (Measure.infinitePi (fun _ : ℕ => (L.edgeDraw J a hJ H).toMeasure)).real
      {ω | ∃ q : ℕ → Check V,
        (∀ l < n, ∀ e, ω l = some e →
          (q l).Sound G (L.pin true) (L.pin false) b A γ H J ε c e) ∧
        ¬ ((∃ m, Wins ω q γ n m) ∧ ∀ m, Wins ω q γ n m →
          Divider p b A i j (fraction γ) (vertices G (q m).center (coreRadius b)))} ≤ δ := by
  have hd := W.draw L hor S hu J a hJ hv hc (herr.trans tol.draw)
  have hg := S.pos
  have hmiss := Confidence.miss_set (L.edgeDraw J a hJ H).toMeasure _
    (Set.toFinite _).measurableSet n hd
  refine (measureReal_mono ?_).trans (hmiss.trans
    (Confidence.decay (by positivity) (by nlinarith [S.small]) hδ hn))
  rintro ω ⟨q,hq,hbad⟩ l hl he
  exact hbad (W.choose S hu tol room hq ⟨l,hl,he⟩)

end PathPrinting.Balls
