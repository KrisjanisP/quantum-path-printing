module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

namespace PathPrinting.Forest

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- In a forest, deleting arbitrary edges preserves connectivity exactly when
    the unique simple path avoids the deleted set. -/
theorem reachable_deleteEdges_iff_path_avoids (hG : G.IsAcyclic)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) (S : Set (Sym2 V)) :
    (G.deleteEdges S).Reachable x y ↔ ∀ e ∈ p.edges, e ∉ S := by
  classical
  constructor
  · rintro ⟨q⟩
    let r := q.bypass.mapLe (G.deleteEdges_le S)
    have hr : r.IsPath := q.bypass_isPath.mapLe _
    have heq : r = p := Subtype.mk.inj (hG.subsingleton_path x y |>.elim ⟨r, hr⟩ ⟨p, hp⟩)
    intro e he
    have he' : e ∈ q.bypass.edges := by
      rw [← heq] at he
      simpa [r, Walk.edges_mapLe_eq_edges] using he
    have hedge := q.bypass.edges_subset_edgeSet he'
    exact (by simpa [edgeSet_deleteEdges] using hedge : e ∈ G.edgeSet ∧ e ∉ S).2
  · intro h
    exact ⟨p.toDeleteEdges S h⟩

/-- Every path from the piece to the far side of the bridge consists of an
    internal prefix ending at the near endpoint, then the bridge, then a suffix. -/
theorem path_first_exit (hG : G.IsAcyclic) {D : Set V} {u v x y : V}
    (hu : u ∈ D) (hv : v ∉ D) (hx : x ∈ D) (huv : G.Adj u v)
    (hD : ∀ a ∈ D, ∀ b ∈ D, ∃ w : G.Walk a b, ∀ z ∈ w.support, z ∈ D)
    (hy : (G.deleteEdges {s(u, v)}).Reachable v y)
    (p : G.Walk x y) (hp : p.IsPath) :
    ∃ (a : G.Walk x u) (b : G.Walk v y),
      a.IsPath ∧ (∀ z ∈ a.support, z ∈ D) ∧ b.IsPath ∧
      p = a.append (Walk.cons huv b) := by
  classical
  obtain ⟨w, hw⟩ := hD x hx u hu
  let a := w.bypass
  have ha : a.IsPath := w.bypass_isPath
  have haD : ∀ z ∈ a.support, z ∈ D := fun z hz => hw z (w.support_bypass_subset_support hz)
  have hav : v ∉ a.support := fun h => hv (haD v h)
  have hae : s(u, v) ∉ a.edges := by
    intro he
    apply hav
    exact Walk.mem_support_iff_exists_mem_edges.mpr (Or.inr ⟨s(u, v), he, by simp⟩)
  let ad := a.toDeleteEdges {s(u, v)} (by
    intro e he hes
    apply hae
    simpa using (show e = s(u, v) from by simpa using hes) ▸ he)
  obtain ⟨q⟩ := hy
  let bd := q.bypass
  let b := bd.mapLe (G.deleteEdges_le {s(u, v)})
  have hb : b.IsPath := q.bypass_isPath.mapLe _
  have hbridge : ¬ (G.deleteEdges {s(u, v)}).Reachable u v :=
    (isAcyclic_iff_forall_adj_isBridge.mp hG huv)
  have hdis : a.support.Disjoint b.support := by
    apply List.disjoint_left.mpr
    intro z hza hzb
    apply hbridge
    have hz1 : z ∈ ad.support := by simpa [ad] using hza
    have hz2 : z ∈ bd.support := by simpa [b, Walk.support_mapLe_eq_support] using hzb
    exact (Walk.reachable_of_mem_support ad.end_mem_support hz1).trans
      (Walk.reachable_of_mem_support hz2 bd.start_mem_support)
  have hab : (a.append (Walk.cons huv b)).IsPath := by
    apply (Walk.isPath_append _ _).mpr
    exact ⟨ha, by simpa using hb, by simpa using hdis⟩
  have heq : p = a.append (Walk.cons huv b) :=
    Subtype.mk.inj (hG.subsingleton_path x y |>.elim ⟨p, hp⟩ ⟨_, hab⟩)
  exact ⟨a, b, ha, haD, hb, heq⟩

end PathPrinting.Forest
