module

public import PathPrinting.AdmitGap

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow

variable {V : Type} [Fintype V] {G : SimpleGraph V} {x y : V}
  {H ε a : ℝ}
attribute [local instance] Classical.propDecidable

def trueScore (G : SimpleGraph V) (x y : V) (H : ℝ) : ℝ :=
  if h : ∃ r, IsResistance G x y r then H / (H + Classical.choose h) else 0

def deletionScore (G : SimpleGraph V) (x y : V) (H : ℝ) (e : G.edgeSet) :=
  trueScore (G.deleteEdges {e.val}) x y H

theorem score_exact (hxy : x ≠ y) : Accurate G x y H 0 (trueScore G x y H) := by
  classical
  by_cases hc : G.Reachable x y
  · obtain ⟨r, hr, _⟩ := resistance_le_dist hxy hc
    have hex : ∃ r, IsResistance G x y r := ⟨r, hr⟩
    have hs := Classical.choose_spec hex
    constructor
    · intro R hR
      have heq : Classical.choose hex = R :=
        le_antisymm (hR.2.2 _ hs.2.1) (hs.2.2 _ hR.2.1)
      simp [trueScore, dite_eq_left hex, heq]
    · intro h
      exact (h hc).elim
  · have hex : ¬ ∃ r, IsResistance G x y r := by
      rintro ⟨r, hr⟩
      have h := resistanceGE_unreachable hc (show 0 < r + 1 by linarith [hr.1])
      linarith [hr.2.2 _ h]
    constructor
    · intro R hR
      exact (hex ⟨R, hR⟩).elim
    · intro _
      simp [trueScore, hex]

theorem score_close (hxy : x ≠ y) (ha : Accurate G x y H ε a) :
    |a - trueScore G x y H| ≤ ε := by
  classical
  by_cases hc : G.Reachable x y
  · obtain ⟨r, hr, _⟩ := resistance_le_dist hxy hc
    have hz := (score_exact (G := G) (H := H) hxy).1 r hr
    have heq : trueScore G x y H = H / (H + r) := by
      have := abs_le.mp hz
      linarith
    simpa [heq] using ha.1 r hr
  · have hz := (score_exact (G := G) (H := H) hxy).2 hc
    have heq : trueScore G x y H = 0 := by
      have := abs_le.mp hz
      linarith
    simpa [heq] using ha.2 hc

theorem mark_score (p : G.Walk x y) (hd : 0 < p.length) (hH : 0 < H)
    (e : G.edgeSet) (he : e ∈ costlyEdges p) :
    deletionScore G x y H e ≤ H / (H + p.length) := by
  classical
  have hg : ResistanceGE (G.deleteEdges {e.val}) x y (p.length : ℝ) :=
    (Finset.mem_filter.mp he).2.2
  have h := (score_exact (G := G.deleteEdges {e.val}) (H := H) hg.distinct).upper
    hH (show 0 < (p.length : ℝ) by exact_mod_cast hd) hg
  simpa [deletionScore] using h

theorem low_on_path (p : G.Walk x y) (hxy : x ≠ y) (hH : 0 < H)
    (e : G.edgeSet) (he : deletionScore G x y H e < H / (H + p.length)) :
    e.val ∈ p.edges := by
  classical
  by_contra hn
  let w := p.toDeleteEdges {e.val} (by
    intro f hf
    simpa using fun h : f = e.val => hn (h ▸ hf))
  obtain ⟨r, hr, hb⟩ := resistance_le_dist hxy w.reachable
  have hdist : ((G.deleteEdges {e.val}).dist x y : ℝ) ≤ p.length := by
    have hw := SimpleGraph.dist_le w
    exact_mod_cast (by simpa [w] using hw)
  have hs := (score_exact (G := G.deleteEdges {e.val}) (H := H) hxy).1 r hr
  have hval : deletionScore G x y H e = H / (H + r) := by
    have := abs_le.mp hs
    dsimp [deletionScore]
    linarith
  have hle : H / (H + p.length) ≤ H / (H + r) :=
    div_le_div_of_nonneg_left hH.le (add_pos hH hr.1)
      (add_le_add_right (hb.trans hdist) H)
  linarith

end PathPrinting.Electrical
