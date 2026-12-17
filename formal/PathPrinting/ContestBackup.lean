module

public import PathPrinting.ContestGraph
public import PathPrinting.Change

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow

variable {V : Type} [Fintype V] {D : SimpleGraph V} {x y : V}
  {p : D.Walk x y} {e : D.edgeSet} {μ ζ : ℝ}

theorem backup_witness (hp : Witness p μ) (hl : 0 < p.length)
    (hbad : ¬ OnOptimum D x y e) (hf : NearEdge D x y ζ e) :
    ∃ (q : (D.deleteEdges {e.val}).Walk x y) (r : ℝ),
      q.mapLe (D.deleteEdges_le _) = p ∧ q.length = p.length ∧ Witness q μ ∧
      IsResistance (D.deleteEdges {e.val}) x y r ∧
      (q.length : ℝ) - r ≤ ζ * p.length := by
  have he : e.val ∉ p.edges := fun h => hbad ⟨p, hp.1, h⟩
  let q := p.toDeleteEdge e.val he
  have hmap : q.mapLe (D.deleteEdges_le _) = p := Walk.mapLe_toDeleteEdges_eq _ _
  have hlen : q.length = p.length := by
    rw [← hmap, Walk.length_mapLe]
  have hshort : q.length = (D.deleteEdges {e.val}).dist x y :=
    shortest_in_subgraph (D.deleteEdges_le _) q (hlen.trans hp.1)
  have hw : Witness q μ := ⟨hshort, hp.2.toDeleteEdge _ he⟩
  have hxy : x ≠ y := by
    intro h
    subst y
    have := p.isPath_of_length_eq_dist hp.1
    have := Walk.isPath_iff_nil.mp this
    simp_all
  obtain ⟨r, hr, _⟩ := resistance_le_dist hxy q.reachable
  refine ⟨q, r, hmap, hlen, hw, hr, ?_⟩
  have hnear := hr.2.2 _ hf
  rw [← hp.1] at hnear
  rw [hlen]
  nlinarith

end PathPrinting.Electrical
