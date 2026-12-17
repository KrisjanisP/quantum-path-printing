module

public import PathPrinting.Exit
public import PathPrinting.Meetings

@[expose] public section
noncomputable section

namespace PathPrinting.Forest
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {x y : V}

theorem sample_on_path (hG : G.IsAcyclic) (p : G.Walk x y) (hp : p.IsPath)
    (e : G.edgeSet) :
    ¬(G.deleteEdges {e.val}).Reachable x y ↔ e.val ∈ p.edges := by
  classical
  rw [reachable_deleteEdges_iff_path_avoids hG p hp]
  simp

theorem orient_sample (hG : G.IsAcyclic) (p : G.Walk x y) (hp : p.IsPath)
    (e : G.edgeSet) (hcut : ¬(G.deleteEdges {e.val}).Reachable x y) :
    ∃ (u v : V) (l : G.Walk x u) (r : G.Walk v y) (h : G.Adj u v),
      e.val = s(u,v) ∧ p = l.append (Walk.cons h r) ∧
      (G.deleteEdges {e.val}).Reachable x u ∧
      ¬(G.deleteEdges {e.val}).Reachable x v := by
  classical
  have he := (sample_on_path hG p hp e).mp hcut
  obtain ⟨u,v,l,h,r,hs,heq⟩ := GraphFlow.split_edge p e he
  have hn := hp.isTrail.edges_nodup
  rw [hs, Walk.edges_append, Walk.edges_cons] at hn
  have hnl : s(u,v) ∉ l.edges :=
    fun hmem => (List.nodup_append.mp hn).2.2 _ hmem _ (List.mem_cons_self ..) rfl
  have hnr : s(u,v) ∉ r.edges := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).1
  have hl : ∀ a ∈ l.edges, a ∉ ({e.val} : Set (Sym2 V)) := by
    intro a ha hm
    apply hnl
    have : a = s(u,v) := by simpa [heq] using hm
    simpa [this] using ha
  have hr : ∀ a ∈ r.edges, a ∉ ({e.val} : Set (Sym2 V)) := by
    intro a ha hm
    apply hnr
    have : a = s(u,v) := by simpa [heq] using hm
    simpa [this] using ha
  refine ⟨u,v,l,r,h,heq,hs,⟨l.toDeleteEdges _ hl⟩, ?_⟩
  intro hv
  exact hcut (hv.trans ⟨r.toDeleteEdges _ hr⟩)

end PathPrinting.Forest
