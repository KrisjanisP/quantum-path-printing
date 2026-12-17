module

public import PathPrinting.BondDistance
public import PathPrinting.CoreLead
public import PathPrinting.WitnessMap

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph GraphFlow

variable {V : Type*} {G : SimpleGraph V} {x y z a b : V} {L : ℝ}

/-- Isolate a vertex, leaving the address space unchanged. -/
abbrev puncture (G : SimpleGraph V) (z : V) : SimpleGraph V :=
  G.deleteEdges {e | z ∈ e}

theorem avoiding {p : G.Walk a b} (hn : z ∉ p.support) :
    ∀ e ∈ p.edges, e ∈ (puncture G z).edgeSet := by
  intro e he
  rw [puncture,edgeSet_deleteEdges]
  exact ⟨p.edges_subset_edgeSet he,fun h => hn (Walk.mem_support_of_mem_edges he h)⟩

theorem avoids_pin (h : a ≠ z) (p : (puncture G z).Walk a b) : z ∉ p.support := by
  intro hv
  have hr : z ∈ p.reverse.support := by simpa using hv
  obtain ⟨e,he,hz⟩ := (Walk.mem_support_iff_exists_mem_edges.mp hr).resolve_left h.symm
  have hm := p.reverse.edges_subset_edgeSet he
  rw [puncture,edgeSet_deleteEdges] at hm
  exact hm.2 hz

variable [Fintype V]

/-- The weak threshold suffices, including infinite resistance. -/
def Stop (G : SimpleGraph V) (x y z : V) (L : ℝ) : Prop :=
  z = x ∨ z = y ∨ ResistanceGE (puncture G z) x y (100*L)

theorem Stop.hit (hz : Stop G x y z L) (hl : 0 < L)
    (p : G.Walk x y) (hp : (p.length : ℝ) ≤ 2*L) : z ∈ p.support := by
  rcases hz with rfl|rfl|hz
  · exact p.start_mem_support
  · exact p.end_mem_support
  by_contra hn
  let q := p.transfer (puncture G z) (avoiding hn)
  obtain ⟨_,hr,hd⟩ := resistance_le_dist hz.distinct q.reachable
  have he : ((puncture G z).dist x y : ℝ) ≤ p.length := by
    exact_mod_cast (show (puncture G z).dist x y ≤ p.length by
      simpa only [q,Walk.length_transfer] using dist_le q)
  linarith [hr.2.2 _ hz]

theorem Stop.of_required (hz : Required G x y z) (hl : 0 < L) :
    Stop G x y z L := by
  by_cases h : z = x
  · exact Or.inl h
  refine Or.inr (Or.inr (resistanceGE_unreachable ?_ (by positivity)))
  rintro ⟨p⟩
  exact avoids_pin (Ne.symm h) p
    (by simpa only [Walk.support_mapLe_eq_support] using hz (p.mapLe (G.deleteEdges_le _)))

theorem Stop.flip (hz : Stop G x y z L) : Stop G y x z L := by
  rcases hz with h|h|h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (resistance_symm.mp h))

end PathPrinting.Blocks
