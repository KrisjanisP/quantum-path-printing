module

public import PathPrinting.TreeMeet

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph

variable {V : Type*} {G T : SimpleGraph V} {x y z m u v : V} {S : Set V}
    {es : List (Sym2 V)} {w : ℕ}

/-- Proof history, never read by the controller. Every spent edge has
both ends beyond the current pin and the first tree still survives. -/
structure Retired (G T : SimpleGraph V) (x z : V) (S : Set V) (es : List (Sym2 V)) : Prop where
  peel : Peel G S es
  survives : T ≤ G.deleteEdges {e | e ∈ es}
  past : ∀ e ∈ es, ∀ t ∈ e, Leads T x z t

theorem Retired.start (h : T ≤ G) (x z : V) (S : Set V) : Retired G T x z S [] := by
  refine ⟨.nil,?_,by simp⟩
  simpa [deleteEdges_empty] using h

theorem Retired.extend [Finite V] (r : Retired G T x z S es) (ht : T.IsAcyclic)
    (hs : Block (core G x y) S) (hz : z ∈ S) (h : Move G T x y z m u v) :
    m ∈ S ∧ Retired G T x m S (s(u,v) :: es) := by
  have hg := r.survives.trans (G.deleteEdges_le _)
  obtain ⟨hu,hv,hm⟩ := h.inside ht hg hs hz
  have he : s(u,v) ∉ es := fun he =>
    mt (h.early.at_end ht).mpr h.strict (r.past _ he u (by simp))
  have keep : ∀ ⦃a b⦄, T.Adj a b → s(a,b) ≠ s(u,v) := by
    intro a b hab heq
    exact h.outside ht (T.mem_edgeSet.mp (heq ▸ (show s(a,b) ∈ T.edgeSet from hab)))
  have hsub : T ≤ (G.deleteEdges {e | e ∈ es}).deleteEdges {s(u,v)} :=
    fun _ _ hab => deleteEdges_adj.mpr ⟨r.survives hab,keep hab⟩
  have hstep := Peel.cons r.peel (deleteEdges_adj.mpr ⟨h.edge.1,he⟩) hu hv
    ((h.through ht).reach.mono hsub)
  refine ⟨hm,hstep,?_,?_⟩
  · intro a b hab
    exact deleteEdges_adj.mpr ⟨hg hab,fun he' =>
      (List.mem_cons.mp he').elim (keep hab) (deleteEdges_adj.mp (r.survives hab)).2⟩
  · intro e he' t ht'
    have hlead := h.early.1.must ht
    rcases List.mem_cons.mp he' with rfl|he'
    · rcases Sym2.mem_iff.mp ht' with rfl|rfl
      · exact h.early.2.1.must ht
      · exact hlead.trans (h.late.2.1.must ht)
    · exact hlead.trans (r.past e he' t ht')

theorem Retired.room [Finite V] (r : Retired G T x z S es) (ht : T.IsAcyclic)
    (hw : Bounded (core G x y) w) (hs : Block (core G x y) S)
    (hz : z ∈ S) (h : Move G T x y z m u v) : es.length < w :=
  Nat.lt_of_succ_le (hw.restarts hs (r.extend ht hs hz h).2.peel)

end PathPrinting.Blocks
