module

public import PathPrinting.BandEnergy
public import PathPrinting.EdgeDraw
public import PathPrinting.EdgeMass
public import PathPrinting.FirstReturn

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow Slots Confidence MeasureTheory
open scoped GraphFlow

variable {V D : Type} [Fintype V] [Fintype D] {G : SimpleGraph V} {x y : V}
  {F : G.edgeSet → ℝ} {f : V → ℝ} {γ ε H w lo d : ℝ} {i j : ℕ}

def liveSet {E : Type} (M : Finset E) := some '' (↑M : Set E)

def outside (p : G.Walk x y) : Finset G.edgeSet := by
  classical
  exact Finset.univ.filter fun e => e.val ∉ p.edges

/-- No conditioning on the sample being an edge. Only the walk
measurement is used; the random endpoint will be drawn afterwards. -/
structure Samples (p : G.Walk x y) (F : G.edgeSet → ℝ)
    (μ : PMF (Option G.edgeSet)) (γ ε : ℝ) : Prop where
  pos : 0 < (p.length:ℝ)
  rate : 0 < γ
  lower : ∀ M : Finset G.edgeSet, γ/(64*p.length) * (∑ e ∈ M, (F e)^2) - ε ≤
    chance μ (liveSet M)
  off : chance μ (liveSet (outside p)) ≤ (p.length - energy F)/p.length + ε

local instance bandOptionMeasurable {E : Type} : MeasurableSpace (Option E) := ⊤

theorem finite_samples (L : Layout V Bool G.edgeSet D) (hor : IsOrientation G L.G)
    {p : G.Walk (L.pin true) (L.pin false)} (hp : p.IsPath) (hl : 0 < p.length)
    (hF : Electric L.G (L.pin true) (L.pin false) F)
    (hg : 0 < γ) (hH : (p.length:ℝ) ≤ H) (hu : H ≤ 16*p.length/γ)
    (J a : ℕ) (hJ : 2 ≤ J) {c : V → ℝ} (hv : L.Valid c H) (hc : ∀ v, 0 ≤ c v)
    (herr : 2*‖L.twoState H J 1‖ + 2/(2:ℝ)^a ≤ ε) :
    Samples p F (L.edgeDraw J a hJ H) γ ε := by
  classical
  have hd : 0 < (p.length:ℝ) := by exact_mod_cast hl
  have hr := sub_nonneg.mp (path_deficit_nonneg L.G hor p hp hF)
  have ht := prefactor hd hg hH hu (energy_nonneg F) hr
  have he (M : Finset G.edgeSet) :
      |chance (L.edgeDraw J a hJ H) (liveSet M) -
        H/(H+energy F)^2 * (∑ e ∈ M, (F e)^2)| ≤ ε := by
    have h := (L.edgeDraw_error J a hJ (hd.trans_le hH) hv hc hF (liveSet M)).trans herr
    rw [Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (by trivial),
      liveSet, edgeLaw_finset] at h
    exact h
  refine ⟨hd,hg,?_,?_⟩
  · intro M
    have := mul_le_mul_of_nonneg_right ht.1
      (Finset.sum_nonneg (s := M) (fun e _ => sq_nonneg (F e)))
    linarith [(abs_le.mp (he M)).1]
  · have hs : ∑ e ∈ outside p, (F e)^2 ≤ (p.length:ℝ) - energy F :=
      off_path_energy_le_deficit L.G hor p hp hF
    have hm := mul_le_mul ht.2 hs (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    rw [one_div, ← div_eq_inv_mul] at hm
    linarith [(abs_le.mp (he (outside p))).2]

variable {p : G.Walk x y} {N : Net V G.edgeSet} {μ : PMF (Option G.edgeSet)}

theorem Samples.passage (h : Samples p F μ γ ε)
    (hor : IsOrientation G N) (hp : p.length = G.dist x y) (hf : F = grad N f)
    (q : Passage (voltage p f) p.length (energy F) lo w i j)
    (hw : 0 ≤ w) (hd : 0 < d) (hlen : (j:ℝ)-i ≤ d) :
    γ*w^2/(1024*p.length*d) - ε ≤ chance μ (liveSet (portion p i j)) := by
  have ht := h.pos
  have hg := h.rate
  refine le_trans ?_ (h.lower _)
  refine sub_le_sub ?_ le_rfl
  have hh := mul_le_mul_of_nonneg_left (q.current hor hp hf hw hd hlen)
    (show 0 ≤ γ/(64*p.length) by positivity)
  apply le_trans _ hh
  apply le_of_eq
  field_simp
  ring

end PathPrinting.Electrical
