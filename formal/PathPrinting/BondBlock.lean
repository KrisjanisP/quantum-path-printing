module

public import PathPrinting.BondFrame
public import PathPrinting.BlockSize

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph
variable {V : Type*} [Finite V] {C D : SimpleGraph V} {U T S : Set V}
    {a b x y : V} {F : Set (Sym2 V)}

/-- A same-side connection in the ambient graph can be made inside
the block without using any removed crossing edge. -/
theorem Block.retain (h : Block C S) (hx : x ∈ S) (hy : y ∈ S) (hl : Link C T x y)
    (hf : ∀ u ∈ T, ∀ v ∈ T, s(u,v) ∉ F) : Link (C.deleteEdges F) S x y := by
  obtain ⟨p,hp,ht⟩ := hl.simple
  have hr : Link C (S ∩ T) x y := ⟨p,fun v hv => ⟨h.path hx hy hp v hv,ht v hv⟩⟩
  exact (hr.replace (H := C.deleteEdges F) fun {u v} hu hv he =>
    Link.edge (deleteEdges_adj.mpr ⟨he,hf u hu.2 v hv.2⟩) hu hv).mono Set.inter_subset_left

omit [Finite V] in
theorem Across.inside (h : Across C D U a b) (hs : rim D U ⊆ S) :
    boundary D U ⊆ inside C S := by
  intro e he
  obtain ⟨x,y,rfl,hd,hx,hy⟩ := boundary_pair he
  obtain ⟨hl,hr⟩ := rim_pair hd hx hy
  exact inside_mk.mpr ⟨(h hd hx hy).1,hs hl,hs hr⟩

theorem Across.detour (h : Across C D U a b) (hs : rim D U ⊆ S) (hc : Block C S)
    (hd : D.Adj x y) (hx : x ∉ U) (hy : y ∈ U)
    (hf : F ⊆ boundary D U) (keep : s(x,y) ∉ F) :
    ∀ ⦃u v⦄, D.Adj u v → u ∉ U → v ∈ U → Link (C.deleteEdges F) S u v := by
  intro u v he hu hv
  obtain ⟨hl,hr⟩ := rim_pair hd hx hy
  obtain ⟨hu',hv'⟩ := rim_pair he hu hv
  obtain ⟨hxy,hax,hyb⟩ := h hd hx hy
  obtain ⟨_,hau,hvb⟩ := h he hu hv
  have hleft := hc.retain (hs hu') (hs hl) (hau.symm.trans hax) (F := F)
    (fun _ hw _ hz hwz => (cross_mk _ _ _).mp (hf hwz).2 (iff_of_false hw hz))
  have hright := hc.retain (hs hr) (hs hv') (hyb.trans hvb.symm) (F := F)
    (fun _ hw _ hz hwz => (cross_mk _ _ _).mp (hf hwz).2 (iff_of_true hw hz))
  exact hleft.trans ((Link.edge (deleteEdges_adj.mpr ⟨hxy,keep⟩) (hs hl) (hs hr)).trans hright)

/-- Removing all but one edge of the cut preserves connectivity of the
block containing its endpoints. Other edges of C need no classification. -/
theorem Across.joined (h : Across C D U a b) (hs : rim D U ⊆ S) (hc : Block C S)
    {e : Sym2 V} (he : e ∈ boundary D U) :
    Joined (C.deleteEdges (boundary D U \ {e})) S := by
  obtain ⟨x,y,rfl,hd,hx,hy⟩ := boundary_pair he
  let F := boundary D U \ {s(x,y)}
  have route := h.detour hs hc hd hx hy (F := F) Set.sdiff_subset (fun e => e.2 rfl)
  refine ⟨hc.1.nonempty,fun _ _ hu hv => (hc.2.1.link hu hv).replace ?_⟩
  intro u v hus hvs huv
  by_cases hf : s(u,v) ∈ F
  · obtain ⟨i,j,hij,he',hi,hj⟩ := boundary_pair hf.1
    rcases Sym2.eq_iff.mp hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact route he' hi hj
    · exact (route he' hi hj).symm
  · exact Link.edge (deleteEdges_adj.mpr ⟨huv,hf⟩) hus hvs

theorem Across.small (h : Across C D U a b) {w : ℕ} (hw : Bounded C w) :
    (boundary D U).ncard ≤ w + 1 := by
  rcases (boundary D U).eq_empty_or_nonempty with he|⟨e,he⟩
  · simp [he]
  obtain ⟨x,y,_,hd,hx,hy⟩ := boundary_pair he
  obtain ⟨hl,hr⟩ := rim_pair hd hx hy
  obtain ⟨S,hs,hc⟩ := h.together.block ⟨x,hl,y,hr,hd.ne⟩
  have hu := (hw hc).removals (Set.sdiff_subset.trans (h.inside hs)) (h.joined hs hc he)
  rw [← Set.ncard_sdiff_singleton_add_one he]
  exact Nat.succ_le_succ hu

end PathPrinting.Blocks
