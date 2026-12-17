module

public import PathPrinting.KruskalIndex

@[expose] public section
namespace PathPrinting.Blocks.Kruskal
open SimpleGraph
variable {V : Type} {G D : SimpleGraph V} {x y : V}

theorem Jump.pull {R : V → Bool → Prop} {p : D.Walk x y} {e : V × V} {hd : D ≤ G}
    (h : Jump R (p.mapLe hd) e) : Jump R p e := by
  have ha := h.1
  have hb := h.2.1
  obtain ⟨k,hk,h₁,h₂⟩ := h.index
  simp only [Walk.length_mapLe,Walk.getVert_map,Hom.coe_ofLE,id_eq] at hk h₁ h₂
  clear h
  induction p generalizing k with
  | nil => exact (Nat.not_lt_zero _ hk).elim
  | cons hadj q ih =>
    cases k with
    | zero =>
      simp only [Walk.getVert_zero,Walk.getVert_cons_succ] at h₁ h₂
      change Jump R (.cons hadj q) (e.1,e.2)
      rw [← h₁,← h₂]
      exact ⟨h₁.symm ▸ ha,h₂.symm ▸ hb,hadj,.nil,q,rfl⟩
    | succ k =>
      have hq := ih k (Nat.succ_lt_succ_iff.mp hk) h₁ h₂
      obtain ⟨_,_,he,hs⟩ := hq
      exact ⟨ha,hb,he,hs.cons hadj⟩

theorem Jump.members {R : V → Bool → Prop} {p : D.Walk x y} {e : V × V}
    (h : Jump R p e) (hp : p.IsPath) (hd : D ≤ G) :
    (core G x y).Adj e.1 e.2 ∧ OnRoute D x y e.1 ∧ OnRoute D x y e.2 := by
  obtain ⟨_,_,he,hs⟩ := h
  have hu := hs.support_subset (Walk.cons he .nil).start_mem_support
  have hv := hs.support_subset (Walk.cons he .nil).end_mem_support
  have route (z : V) (hz : z ∈ p.support) : OnRoute G x y z :=
    ⟨p.mapLe hd,hp.mapLe hd,by simpa only [Walk.support_mapLe_eq_support] using hz⟩
  exact ⟨⟨hd he,route _ hu,route _ hv⟩,⟨p,hp,hu⟩,⟨p,hp,hv⟩⟩

end PathPrinting.Blocks.Kruskal
