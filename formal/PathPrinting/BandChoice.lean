module

public import PathPrinting.BandScreen
public import PathPrinting.BandEstimate

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow Confidence BandTest

variable {V S : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
  {p : G.Walk x y} {N : Net V G.edgeSet} {T : BandTest V S}
  {F : G.edgeSet → ℝ} {f : V → ℝ} {μ : PMF (Option G.edgeSet)}
  {lo w γ ε η a : ℝ} {i j : ℕ}

/-- Invariant for the proof of a jump, not data available to the test.
`Samples` follows from finite walk draws. `Reliable` is the accuracy
requirement for the clamped coordinate measured after the draw. -/
structure Bracket (p : G.Walk x y) (N : Net V G.edgeSet) (F : G.edgeSet → ℝ)
    (f : V → ℝ) (T : BandTest V S) (μ : PMF (Option G.edgeSet)) (w γ ε η : ℝ) : Prop where
  shortest : p.length = G.dist x y
  orient : IsOrientation G N
  electric : Electric N x y F
  gradient : F = grad N f
  samples : Samples p F μ γ ε
  reliable : T.Reliable p (voltage p f) w η
  error : 0 ≤ η

namespace Bracket

variable (h : Bracket p N F f T μ w γ ε η)
include h

theorem profile : Profile (voltage p f) p.length (energy F) :=
  voltage_profile h.orient (p.isPath_of_length_eq_dist h.shortest) h.electric h.gradient

theorem zone_lower (q : Passage (voltage p f) p.length (energy F) lo w i j)
    (hw : 0 ≤ w) {d : ℝ} (hd : 0 < d) (hlen : (j:ℝ)-i ≤ d) (s : S) :
    γ*w^2/(1024*p.length*d) - ε - η ≤
      chance (T.trial N μ lo w s) (Sum.inr '' zone N p i j) :=
  (sub_le_sub (h.samples.passage h.orient h.shortest h.gradient q hw hd hlen) le_rfl).trans
    (h.reliable.zone_mass h.shortest h.orient h.error q μ s)

theorem trials (ha : 0 < a)
    (hl : ∀ s, a ≤ chance (T.trial N μ lo w s) (Sum.inr '' zone N p i j))
    (m : ℕ) (s : S) :
    chance (T.select N μ lo w m s) (some '' (genuine N p (voltage p f) lo w)ᶜ) ≤
        ((p.length - energy F)/p.length + ε + η)/a ∧
      chance (T.select N μ lo w m s) {none} ≤ (1-a)^m := by
  have ha' := (hl s).trans (chance_one _ _)
  have hb : 0 ≤ (p.length - energy F)/p.length + ε + η :=
    add_nonneg (le_trans ENNReal.toReal_nonneg h.samples.off) h.error
  apply firstReturn_bound _ _ ha ha' hb
  · intro t
    have hsub : (Set.range Sum.inl : Set (S ⊕ (G.edgeSet × Bool))) ⊆
        (Sum.inr '' zone N p i j)ᶜ := by
      rintro _ ⟨s,rfl⟩
      simp
    apply (chance_mono hsub).trans
    rw [chance_compl]
    exact sub_le_sub le_rfl (hl t)
  · intro t
    exact (h.reliable.bad_mass h.shortest h.orient h.error μ lo t).trans
      (add_le_add h.samples.off le_rfl)

end Bracket
end PathPrinting.Electrical
