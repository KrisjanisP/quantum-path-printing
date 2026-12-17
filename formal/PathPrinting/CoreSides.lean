module

public import PathPrinting.CoreOrder

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {s t a b x y : V} {S T : Set V}

theorem outside_links {p : G.Walk x y}
    (h : ∀ z ∈ p.support, z ∈ S → z = a) :
    (G.deleteEdges (inside G S)).Reachable x y := by
  have ho : ∀ e ∈ p.edges, e ∉ inside G S := by
    intro e he hm
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨huv,hu,hv⟩ := inside_mk.mp hm
      exact huv.ne ((h u (Walk.mem_support_of_mem_edges he (by simp)) hu).trans
        (h v (Walk.mem_support_of_mem_edges he (by simp)) hv).symm)
  exact ⟨p.toDeleteEdges _ ho⟩

variable [Finite V]

/-- Every vertex in the terminal core outside S attaches to either
the entrance or the exit, never an internal block vertex. -/
theorem Passage.sides (h : Passage G s t S a b) (hx : OnRoute G s t x) (hn : x ∉ S) :
    Gate G S x a ∨ Gate G S x b := by
  obtain ⟨p,hp,hm⟩ := hx
  obtain ⟨l,q,r,rfl,hl,hq,hr⟩ := h.split hp
  simp only [Walk.mem_support_append_iff] at hm
  rcases hm with hm|hm|hm
  · obtain ⟨u,v,rfl⟩ := Walk.mem_support_iff_exists_append.mp hm
    exact Or.inl ⟨h.entry.1,outside_links (p := v) fun z hz =>
      hl z ((Walk.mem_support_append_iff _ _).mpr (Or.inr hz))⟩
  · exact (hn (hq _ hm)).elim
  · obtain ⟨u,v,rfl⟩ := Walk.mem_support_iff_exists_append.mp hm
    exact Or.inr ⟨h.exit.1,(outside_links (p := u) fun z hz =>
      hr z ((Walk.mem_support_append_iff _ _).mpr (Or.inl hz))).symm⟩

theorem Passage.contact (h : Passage G s t S a b) (ht : Block (core G s t) T)
    (hne : S ≠ T) (hx : x ∈ S) (hx' : x ∈ T) : x = a ∨ x = b := by
  have he : ∀ z ∈ T, z ∈ S → z = x := fun z hz hzs =>
    by_contra fun hn => hne (h.block.unique ht ⟨z,⟨hzs,hz⟩,x,⟨hx,hx'⟩,hn⟩)
  obtain ⟨y,hy,hyx⟩ := ht.1.exists_ne x
  obtain ⟨p,hp⟩ := ht.ambient.2.1.link hy hx'
  have hg : Gate G S y x := ⟨hx,outside_links (p := p) (fun z hz => he z (hp z hz))⟩
  exact (h.sides (ht.onRoute hy) (fun e => hyx (he y hy e))).imp
    (fun k => hg.unique k h.block.full) (fun k => hg.unique k h.block.full)

end PathPrinting.Blocks
