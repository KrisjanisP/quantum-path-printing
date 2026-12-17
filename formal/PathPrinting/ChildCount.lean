module

public import PathPrinting.Prepare
public import PathPrinting.ZoneCount

@[expose] public section

namespace PathPrinting.Forest.CutPlan

open SimpleGraph

variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : CutPlan G)

theorem child_count (hQ : Q.Valid) (σ : Q.Seeds) (v : V) (i : ℕ)
    {x y : V} (p : G.Walk x y) (hp : p.IsSubwalk Q.route)
    (hs : ∀ z, z ∈ p.support ↔ z ∈ Q.route.support ∧ (Q.graph σ v i).Reachable v z) :
    (zones (Q.graph σ v (i+1)) p).card =
      1 + (Q.cutLabels σ i p (Q.state σ v i).disabled).card := by
  classical
  have hpath := Walk.isPath_of_isSubwalk hp hQ.path
  have hrx := ((hs x).mp p.start_mem_support).2
  have hry := ((hs y).mp p.end_mem_support).2
  have hret (e : Sym2 V) (he : e ∈ p.edges) : e ∈ (Q.graph σ v i).edgeSet :=
    retains_edge hQ.forest (G.deleteEdges_le _) p hpath (hrx.symm.trans hry) he
  have hstate := Q.update_piece hQ σ v i p hp hs
  have hfilter : p.edges.filter (outside (Q.graph σ v (i+1))) =
      p.edges.filter (Q.combinedHit σ (i+1) (Q.disable σ i p (Q.state σ v i).disabled)) := by
    apply List.filter_congr
    intro e he
    have heold := hret e he
    simp only [graph, edgeSet_deleteEdges, Set.mem_sdiff] at heold
    simp [outside, combinedHit, graph, hstate, edgeSet_deleteEdges, heold.1, heold.2]
  have hg : Q.graph σ v (i+1) ≤ G := G.deleteEdges_le _
  rw [zones_card hQ.forest hg p hpath, hfilter,
    ← Q.cuts_length σ i _ p hpath]

theorem child_bound (hQ : Q.Valid) (σ : Q.Seeds) (hr : Q.rootOK σ)
    (v : V) (hv : v ∈ Q.route.support) (i : ℕ) (hi : i < Q.m) :
    ∃ Z : Finset (Finset V), Z.card ≤ 1 + Q.L*Q.N^16 ∧
      ∀ x ∈ Q.route.support, (Q.graph σ v i).Reachable v x →
        zone (Q.graph σ v (i+1)) x ∈ Z := by
  classical
  obtain ⟨a, b, p, hp, _, hs⟩ := Q.realized hQ σ hr v hv i hi.le
  refine ⟨zones (Q.graph σ v (i+1)) p, ?_, ?_⟩
  · rw [Q.child_count hQ σ v i p hp hs]
    exact Nat.add_le_add_left (Q.cutLabels_card σ i p _) 1
  · intro x hx hreach
    unfold zones
    exact Finset.mem_image.mpr ⟨x, by simpa using (hs x).mpr ⟨hx, hreach⟩, rfl⟩

end PathPrinting.Forest.CutPlan
