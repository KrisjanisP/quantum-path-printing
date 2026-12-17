module

public import PathPrinting.CoreEdges
public import PathPrinting.BlockDrop
public import PathPrinting.BlockPeel

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph
variable {V : Type*} {G D : SimpleGraph V} {s t a b : V}
    {S : Set V} {w : ℕ}

/-- Deletions may use any new terminals in the original core. -/
theorem Bounded.inherit [Finite V] (hw : Bounded (core G s t) w) (h : D ≤ G)
    (ha : OnRoute G s t a) (hb : OnRoute G s t b) : Bounded (core D a b) w :=
  hw.mono (core_subgraph h ha hb)

/-- In a single original block the whole new core has bounded rank. -/
theorem Block.whole [Finite V] (hs : Block (core G s t) S) (hw : RankLE (core G s t) S w)
    (h : D ≤ G) (ha : a ∈ S) (hb : b ∈ S) (hab : D.Reachable a b) :
    RankLE (core D a b) {v | OnRoute D a b v} w := by
  apply hw.subgraph hs.joined (core_subgraph h (hs.onRoute ha) (hs.onRoute hb))
    _ (core_joined hab).1
  rintro v ⟨p,hp,hv⟩
  exact hs.stays h ha hb hp _ hv

/-- A nonbridge detected in the full graph is still a nonbridge
inside the core, including after any earlier removals. -/
theorem Block.detour (hs : Block (core G s t) S) (ha : a ∈ S) (hb : b ∈ S)
    {F : Set (Sym2 V)} (hr : (G.deleteEdges F).Reachable a b) :
    ((core G s t).deleteEdges F).Reachable a b := by
  obtain ⟨p,hp⟩ := hr.exists_isPath
  have hc := path_edges (G.deleteEdges_le F) (hs.onRoute ha) (hs.onRoute hb) hp
  refine ⟨p.transfer _ (fun e he => ?_)⟩
  have h := p.edges_subset_edgeSet he
  rw [edgeSet_deleteEdges] at h ⊢
  exact ⟨hc e he,h.2⟩

theorem Peel.core (hs : Block (Blocks.core G s t) S) {es : List (Sym2 V)}
    (h : Peel G S es) : Peel (Blocks.core G s t) S es := by
  induction h with
  | nil => exact .nil
  | @cons es x y _ he hx hy hr ih =>
    obtain ⟨he,hn⟩ := deleteEdges_adj.mp he
    refine .cons ih (deleteEdges_adj.mpr ⟨⟨he,hs.onRoute hx,hs.onRoute hy⟩,hn⟩) hx hy ?_
    rw [deleteEdges_deleteEdges] at hr ⊢
    exact hs.detour hx hy hr

theorem Bounded.restarts [Finite V] (hw : Bounded (core G s t) w) (hs : Block (core G s t) S)
    {es : List (Sym2 V)} (h : Peel G S es) : es.length ≤ w :=
  (h.core hs).length_le hs (hw hs)

end PathPrinting.Blocks
