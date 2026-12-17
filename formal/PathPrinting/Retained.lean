module

public import PathPrinting.Boundary

@[expose] public section
namespace PathPrinting.Forest

open SimpleGraph

variable {V : Type} {G K : SimpleGraph V} {x y : V}

theorem retains_edge (hG : G.IsAcyclic) (hK : K ≤ G) (p : G.Walk x y)
    (hp : p.IsPath) (hxy : K.Reachable x y) {e : Sym2 V} (he : e ∈ p.edges) :
    e ∈ K.edgeSet := by
  have h := (scan_none (outside K) p).mp ((scan_inside hG hK p hp).mpr hxy)
  exact (outside_false K e).mp (h e he)

theorem retained_delete (hG : G.IsAcyclic) (hK : K ≤ G) (S : Set (Sym2 V))
    (hxy : K.Reachable x y) (hs : (G.deleteEdges S).Reachable x y) :
    (K.deleteEdges S).Reachable x y := by
  classical
  obtain ⟨w⟩ := hxy
  let p := w.bypass.mapLe hK
  have ha := (reachable_deleteEdges_iff_path_avoids hG p (w.bypass_isPath.mapLe hK) S).mp hs
  exact ⟨w.bypass.toDeleteEdges S (by
    intro e he
    apply ha e
    simpa [p, Walk.edges_mapLe_eq_edges] using he)⟩

theorem avoid_near (hK : K ≤ G) {u v : V} (h : ¬ K.Reachable x u)
    (hxy : K.Reachable x y) : (G.deleteEdges {s(u,v)}).Reachable x y := by
  classical
  obtain ⟨w⟩ := hxy
  have hn : s(u,v) ∉ w.edges := by
    intro he
    have hu : u ∈ w.support :=
      Walk.mem_support_iff_exists_mem_edges.mpr (Or.inr ⟨s(u,v), he, by simp⟩)
    exact h (Walk.reachable_of_mem_support w.start_mem_support hu)
  exact ⟨(w.mapLe hK).toDeleteEdges _ (by
    intro e he hes
    have heq : e = s(u,v) := by simpa using hes
    apply hn
    subst e
    simpa [Walk.edges_mapLe_eq_edges] using he)⟩

end PathPrinting.Forest
