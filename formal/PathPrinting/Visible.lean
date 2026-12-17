module

public import PathPrinting.Cuts

@[expose] public section
noncomputable section

namespace PathPrinting.Forest.CutPlan

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} (Q : CutPlan G)

def visible (S : Set (Sym2 V)) (v : V) : Finset (Hash.Bits Q.r) := by
  classical
  exact Q.labels (Q.route.edges.toFinset.filter fun e =>
    ∀ z ∈ e, (G.deleteEdges S).Reachable v z)

theorem visible_eq (hQ : Q.Valid) (S : Set (Sym2 V)) (v : V)
    {a b : V} (p : G.Walk a b) (hp : p.IsSubwalk Q.route)
    (hs : ∀ z, z ∈ p.support ↔ z ∈ Q.route.support ∧
      (G.deleteEdges S).Reachable v z) : Q.visible S v = Q.segment p := by
  classical
  unfold visible segment
  congr 1
  ext e
  simp only [Finset.mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨he, hreach⟩
    induction e using Sym2.ind with
    | _ u w =>
      have huq : u ∈ Q.route.support := Walk.mem_support_iff_exists_mem_edges.mpr
        (Or.inr ⟨s(u, w), he, by simp⟩)
      have hwq : w ∈ Q.route.support := Walk.mem_support_iff_exists_mem_edges.mpr
        (Or.inr ⟨s(u, w), he, by simp⟩)
      have hup : u ∈ p.support := (hs u).mpr ⟨huq, hreach u (by simp)⟩
      have hwp : w ∈ p.support := (hs w).mpr ⟨hwq, hreach w (by simp)⟩
      by_contra hnot
      have huv : G.Adj u w := (mem_edgeSet G).mp (Q.route.edges_subset_edgeSet he)
      have hbridge := isAcyclic_iff_forall_adj_isBridge.mp hQ.forest huv
      let pd := p.toDeleteEdges {s(u, w)} (by
        intro e he hes
        apply hnot
        simpa using (show e = s(u, w) from by simpa using hes) ▸ he)
      have hup' : u ∈ pd.support := by simpa [pd] using hup
      have hwp' : w ∈ pd.support := by simpa [pd] using hwp
      exact hbridge (Walk.reachable_of_mem_support hup' hwp')
  · intro he
    refine ⟨hp.edges_subset he, ?_⟩
    intro z hz
    exact ((hs z).mp (Walk.mem_support_iff_exists_mem_edges.mpr
      (Or.inr ⟨e, he, hz⟩))).2

theorem visible_congr (S : Set (Sym2 V)) {v w : V}
    (h : (G.deleteEdges S).Reachable v w) : Q.visible S v = Q.visible S w := by
  classical
  unfold visible
  congr 1
  ext e
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨he, hv⟩
    exact ⟨he, fun z hz => h.symm.trans (hv z hz)⟩
  · rintro ⟨he, hw⟩
    exact ⟨he, fun z hz => h.trans (hw z hz)⟩

end PathPrinting.Forest.CutPlan
