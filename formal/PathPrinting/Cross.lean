module

public import PathPrinting.Entries

@[expose] public section
noncomputable section

namespace PathPrinting.Forest.CutPlan

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} (Q : CutPlan G) {x y : V}

theorem cross_hit (σ : Q.Seeds) (i : ℕ) (x y : V)
    (h : (Q.graph σ x i).Adj x y)
    (ho : outside (Q.graph σ x (i+1)) s(x,y) = true) :
    Q.combinedHit σ (i+1) (Q.marked (Q.stamps σ x (i+1)) (i+1)) s(x,y) = true := by
  classical
  rw [Q.marked_stamps σ x le_rfl]
  have he : s(x,y) ∈ (Q.graph σ x i).edgeSet := (mem_edgeSet _).mpr h
  simp only [graph, edgeSet_deleteEdges, Set.mem_sdiff] at he
  simp [outside, graph, state, update, edgeSet_deleteEdges, he.1, he.2] at ho
  simpa [combinedHit, state, update] using (show decide
    (s(x,y) ∈ Q.cuts σ (i+1) ((Q.state σ x (i+1)).disabled)) = true by
      simp [state, update, ho])

theorem prepare_count [Fintype V] (hQ : Q.Valid) (σ : Q.Seeds) (i : ℕ)
    (p : G.Walk x y) (hp : p.IsSubwalk Q.route)
    (hs : ∀ z, z ∈ p.support ↔ z ∈ Q.route.support ∧ (Q.graph σ x i).Reachable x z)
    (one : Fin Q.L → Next V) (many : Finset (Fin Q.L) → Next V)
    (hone : ∀ j ∉ (Q.state σ x i).disabled, Scans p (Q.singleHit σ (i+1) j) (one j))
    (hmany : let D := (Q.state σ x (i+1)).disabled
             Scans p (Q.combinedHit σ (i+1) D) (many D)) :
    Q.prepare x y i (Q.stamps σ x i) one many =
      (Q.stamps σ x (i+1), 1 + (p.edges.filter (outside (Q.graph σ x (i+1)))).length) ∧
    1 + (p.edges.filter (outside (Q.graph σ x (i+1)))).length ≤ 1 + Q.L*Q.N^16 := by
  have he := Q.prepare_eq hQ σ i p hp hs one many hone hmany
  have hc := Q.child_count hQ σ x i p hp hs
  have hz := zones_card hQ.forest (G.deleteEdges_le (Q.state σ x (i+1)).removed) p
    (Walk.isPath_of_isSubwalk hp hQ.path)
  change (zones (Q.graph σ x (i+1)) p).card = _ at hz
  rw [hz] at hc
  change 1 + (p.edges.filter (outside (Q.graph σ x (i+1)))).length =
    1 + (Q.cutLabels σ i p (Q.state σ x i).disabled).card at hc
  rw [hc]
  exact ⟨he.1, by simpa [he.1] using he.2⟩

end PathPrinting.Forest.CutPlan
