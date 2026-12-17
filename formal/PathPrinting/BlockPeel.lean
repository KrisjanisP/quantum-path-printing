module

public import PathPrinting.BlockSize

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {S : Set V} {es : List (Sym2 V)} {w : ℕ}

/-- A newest-first list of successive nonbridge deletions inside `S`. -/
inductive Peel (G : SimpleGraph V) (S : Set V) : List (Sym2 V) → Prop
  | nil : Peel G S []
  | cons {es : List (Sym2 V)} {x y : V} :
      Peel G S es →
      (G.deleteEdges {f | f ∈ es}).Adj x y →
      x ∈ S → y ∈ S →
      ((G.deleteEdges {f | f ∈ es}).deleteEdges {s(x,y)}).Reachable x y →
      Peel G S (s(x,y) :: es)

theorem Peel.nodup (h : Peel G S es) : es.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | cons _ he _ _ _ ih => exact List.nodup_cons.mpr ⟨(deleteEdges_adj.mp he).2, ih⟩

theorem Peel.subset_inside (h : Peel G S es) : {f | f ∈ es} ⊆ inside G S := by
  induction h with
  | nil => simp
  | cons _ he hx hy _ ih =>
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact inside_mk.mpr ⟨(deleteEdges_adj.mp he).1, hx, hy⟩
    · exact ih hf

variable [Finite V]

/-- Every deletion preserves the connectivity of the induced graph on the block. -/
theorem Peel.joined (h : Peel G S es) (hb : Block G S) :
    Joined (G.deleteEdges {f | f ∈ es}) S := by
  induction h with
  | nil => simpa [deleteEdges_empty] using hb.joined
  | @cons es x y _ _ hx hy hr ih =>
    let D := G.deleteEdges {f | f ∈ es}
    have hle : D.deleteEdges {s(x,y)} ≤ G :=
      (D.deleteEdges_le _).trans (G.deleteEdges_le _)
    obtain ⟨p, hp⟩ := hr.exists_isPath
    have hxy : Link (D.deleteEdges {s(x,y)}) S x y := by
      refine ⟨p, ?_⟩
      simpa only [Walk.support_mapLe_eq_support] using hb.path hx hy (hp.mapLe hle)
    have hj : Joined (D.deleteEdges {s(x,y)}) S := by
      refine ⟨ih.1, fun _ _ hu hv => (ih.2 hu hv).replace ?_⟩
      intro u v hus hvs huv
      by_cases he : s(u,v) = s(x,y)
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hxy
        · exact hxy.symm
      · exact Link.edge (deleteEdges_adj.mpr ⟨huv, he⟩) hus hvs
    have hs : {f | f ∈ s(x,y) :: es} = {f | f ∈ es} ∪ {s(x,y)} :=
      Set.ext fun f => by simp [List.mem_cons, or_comm]
    simpa only [D, deleteEdges_deleteEdges, hs] using hj

/-- The initial cycle-rank bound limits the number of successive nonbridge deletions. -/
theorem Peel.length_le (h : Peel G S es) (hb : Block G S) (hw : RankLE G S w) :
    es.length ≤ w := by
  classical
  have hs : {f | f ∈ es} = (es.toFinset : Set (Sym2 V)) := Set.ext fun f => by simp
  have hn := hw.removals h.subset_inside (h.joined hb)
  rwa [hs, Set.ncard_coe_finset, List.toFinset_card_of_nodup h.nodup] at hn

end PathPrinting.Blocks
