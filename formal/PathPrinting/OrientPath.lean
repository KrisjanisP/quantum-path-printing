module

public import PathPrinting.AdmitHit

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow

variable {V : Type} {D : SimpleGraph V} {x y u v : V} {p q : D.Walk x y}
  {e : D.edgeSet} {i j : ℕ} {R : Rules} {s : V × V}

def OnOptimum (D : SimpleGraph V) (x y : V) (e : D.edgeSet) :=
  ∃ q : D.Walk x y, q.length = D.dist x y ∧ e.val ∈ q.edges

def Split (D : SimpleGraph V) (x y : V) (R : Rules) (s : V × V) :=
  ∃ q : D.Walk x y, q.length = D.dist x y ∧ Forward q R s

theorem AtStep.dist (h : AtStep p i u v) (hp : p.length = D.dist x y) :
    D.dist x u = i ∧ D.dist x v = i+1 := by
  obtain ⟨hi,rfl,rfl⟩ := h
  exact ⟨prefix_dist p hp hi.le,prefix_dist p hp hi⟩

theorem AtStep.index (h : AtStep p i u v) (hp : p.length = D.dist x y)
    (hq : q.length = D.dist x y) (hj : j < q.length)
    (he : s(u,v) = s(q.getVert j,q.getVert (j+1))) :
    i = j ∧ AtStep q i u v := by
  have hh := (Sym2.mk_eq_mk_iff (p := (u,v))
    (q := (q.getVert j,q.getVert (j+1)))).mp he
  simp only [Prod.mk.injEq,Prod.swap_prod_mk] at hh
  obtain ⟨hu,hv⟩ := h.dist hp
  have hl := prefix_dist q hq hj.le
  have hr := prefix_dist q hq hj
  rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have heq : i = j := hu.symm.trans hl
    subst j
    exact ⟨rfl,hj,rfl,rfl⟩
  · have h₁ := hu.symm.trans hr
    have h₂ := hv.symm.trans hl
    omega

theorem AtStep.on_path (h : AtStep p i u v) (he : e.val = s(u,v)) :
    e.val ∈ p.edges := by
  have ha : D.Adj u v := by rw [← SimpleGraph.mem_edgeSet,← he]; exact e.property
  exact (h.forward ha).edges_subset (by simp [he])

theorem centralEdge.safe {r : ℝ} (h : centralEdge p r e) (hp : p.length = D.dist x y) :
    OnOptimum D x y e := by
  obtain ⟨k,hk,he⟩ := h
  exact ⟨p,hp,AtStep.on_path (i := k) ⟨hk.1,rfl,rfl⟩ he⟩

theorem step_of_subwalk {adj : D.Adj u v} (h : adj.toWalk.IsSubwalk p) :
    ∃ k, AtStep p k u v := by
  obtain ⟨i,j,hij,hj,hi,hj',hl⟩ := subwalk_indices p adj.toWalk h
  rw [Adj.length_toWalk] at hl
  exact ⟨i,by omega,hi,by rwa [← show j = i+1 by omega]⟩

theorem Forward.transfer (h : Forward p R s) (hp : p.length = D.dist x y)
    (hq : q.length = D.dist x y) (he : s(s.1,s.2) ∈ q.edges) : Forward q R s := by
  obtain ⟨i,hi,hb⟩ := h
  obtain ⟨j,hj,hje⟩ := edge_index q he
  obtain ⟨_,hs⟩ := hi.index hp hq hj hje.symm
  exact ⟨i,hs,by simpa only [Balanced,hp,hq] using hb⟩

end PathPrinting.Electrical
