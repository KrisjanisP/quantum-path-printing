module

public import PathPrinting.WireCut

@[expose] public section
namespace PathPrinting.GraphFlow
open SimpleGraph

variable {V : Type*} {G D : SimpleGraph V} {x y : V}

/-- No prefix of length at most i can already have used the step i
of a shortest walk, even if the prefix follows a different route. -/
theorem short_avoids (q : G.Walk x y) (hq : q.length = G.dist x y)
    {i : ℕ} (hi : i < q.length) (hDG : D ≤ G)
    {z : V} (w : D.Walk x z) (hw : w.length ≤ i) : stepEdge q i ∉ w.edges := by
  intro he
  have hv := w.snd_mem_support_of_mem_edges (show s(q.getVert i,q.getVert (i+1)) ∈ w.edges from he)
  obtain ⟨j,hj,hj'⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  have hd := G.dist_le ((w.take j).mapLe hDG)
  rw [Walk.length_mapLe, Walk.take_length, Nat.min_eq_left hj'] at hd
  rw [hj, prefix_dist q hq (i := i+1) hi] at hd
  omega

lemma shortest_in_subgraph (hDG : D ≤ G) (w : D.Walk x y)
    (hl : w.length = G.dist x y) : w.length = D.dist x y := by
  obtain ⟨v,hv⟩ := w.reachable.exists_walk_length_eq_dist
  have h := G.dist_le (v.mapLe hDG)
  rw [Walk.length_mapLe, hv] at h
  exact le_antisymm (hl.trans_le h) (D.dist_le w)

/-- Substitution in an ambient optimum is sound even if the two
intervals were found in a further deletion graph. -/
theorem substitute_optimum (hDG : D ≤ G) {s t : V} (p : G.Walk s t)
    (hp : p.length = G.dist s t) (w w' : D.Walk x y)
    (hw : (w.mapLe hDG).IsSubwalk p) (he : w'.length = w.length) :
    ∃ (l : G.Walk s x) (r : G.Walk y t),
      p = (l.append (w.mapLe hDG)).append r ∧
      ((l.append (w'.mapLe hDG)).append r).length = G.dist s t ∧
      ((l.append (w'.mapLe hDG)).append r).IsPath := by
  obtain ⟨l,r,h⟩ := hw
  have hlen : ((l.append (w'.mapLe hDG)).append r).length = G.dist s t := by
    rw [← hp, h]
    simp only [Walk.length_append, Walk.length_mapLe, he]
  exact ⟨l,r,h,hlen,Walk.isPath_of_length_eq_dist _ hlen⟩

end PathPrinting.GraphFlow
