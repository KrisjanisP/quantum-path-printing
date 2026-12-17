module

public import PathPrinting.BallChoice
public import PathPrinting.EdgeDraw

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open SimpleGraph GraphFlow Slots
open scoped GraphFlow

variable {V D : Type} [Fintype V] [Fintype D] {G : SimpleGraph V} {s t : V}
  {p : G.Walk s t} {b A i j : ℕ} {α γ H : ℝ}

/-- Mass of the union, with no double counting when the same edge is
incident to several middle balls. No orientation-dependent witness or
chosen endpoint enters the sampling rule. -/
theorem Window.draw [MeasurableSpace (Option G.edgeSet)]
    [MeasurableSingletonClass (Option G.edgeSet)]
    (L : Layout V Bool G.edgeSet D) (hor : IsOrientation G L.G)
    (W : Window p b A α i j (L.pin true) (L.pin false))
    (S : Scale γ ((j-i : ℕ):ℝ) H) (hu : γ ≤ threshold b A α)
    (J a : ℕ) (hJ : 2 ≤ J) {c : V → ℝ} (hv : L.Valid c H) (hc : ∀ v, 0 ≤ c v)
    (herr : 2*‖L.twoState H J 1‖ + 2/(2:ℝ)^a ≤ γ^2/10000) :
    γ^2/512 ≤ (L.edgeDraw J a hJ H).toMeasure.real
      (some '' (↑(middleEdges p b i j) : Set G.edgeSet)) := by
  have hl : minimumLength b α ≤ j-i := by have := W.long; omega
  have hH := W.length_pos.trans_le S.lower
  obtain ⟨w,hw,_⟩ := (W.clock_end S.lower).1.exists_path_of_dist
  obtain ⟨F,hF,_⟩ := exists_electric_le_path G L.G hor w hw
  have hbound := W.promise.original_energy W.right hl W.leftNear W.rightNear hor hF
  have hm := (W.promise.middle_energy W.right hl W.leftNear W.rightNear hor hF).1
  have hγ : γ ≤ middleRate b A α := hu.trans (min_le_left _ _)
  have htotal : Flow.energy F ≤ 2*↑(j-i : ℕ) :=
    hbound.trans (mul_le_mul_of_nonneg_right (by linarith [W.promise.small]) W.length_pos.le)
  have hgap := mass_gap S.pos W.length_pos S.lower S.upper (Flow.energy_nonneg F) htotal
  have hmass := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hγ W.length_pos.le).trans hm)
    (show 0 ≤ H/(H+Flow.energy F)^2 by positivity)
  have he := (abs_le.mp (L.edgeDraw_error J a hJ hH hv hc hF
    (some '' (↑(middleEdges p b i j) : Set G.edgeSet)))).1
  rw [edgeLaw_finset] at he
  linarith

end PathPrinting.Balls
