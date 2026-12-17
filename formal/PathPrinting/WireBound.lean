module

public import PathPrinting.WireCover
public import PathPrinting.CoreChain
public import PathPrinting.BondDistance

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph GraphFlow

variable {V : Type*} [Fintype V] {G D : SimpleGraph V} {s t a b u v : V}
    {S : Set V} {w : ℕ}

/-- Suppression is performed in the terminal core, with degrees taken
there. The same definition applies inside a block by using its gates. -/
structure Suppressed (G : SimpleGraph V) (s t : V) (w : ℕ) : Prop where
  rank : RankLE (core G s t) {v | OnRoute G s t v} w
  count : (cabling G s t).ncard ≤ 3*w+1
  partition : ∀ e, e ∈ (core G s t).edgeSet ↔ ∃! F, F ∈ cabling G s t ∧ e ∈ F
  separate : ∀ F ∈ cabling G s t, ∀ J ∈ cabling G s t, F ≠ J →
    Disjoint F J ∧ points F ∩ points J ⊆ kept (core G s t) s t

theorem suppress (hr : G.Reachable s t) (hw : RankLE (core G s t) {v | OnRoute G s t v} w) :
    Suppressed G s t w := by
  refine ⟨hw,?_,fun _ => wire_partition,fun _ h _ g => wire_intersection (unkept _ _ _) h g⟩
  by_cases hn : s = t
  · subst t
    have he : cabling G s s = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro F h
      obtain ⟨⟨e,he⟩,hs⟩ := wire_inside (H := core G s s) h
      obtain ⟨p,hp,hm⟩ := core_edge.mp (hs he)
      rw [Walk.edges_eq_nil.mpr (hp.nil_iff_eq.mpr rfl)] at hm
      contradiction
    simp [he]
  · exact wire_count hn hr hw

theorem Passage.suppressed (h : Passage G s t S a b) (hw : Bounded (core G s t) w) :
    Suppressed G a b w := by
  obtain ⟨p,_⟩ := h.block.ambient.2.1.link h.entry.1 h.exit.1
  exact suppress p.reachable (h.block.whole (hw h.block) le_rfl h.entry.1 h.exit.1 p.reachable)

theorem Block.suppressed (h : Block (core G s t) S) (hw : Bounded (core G s t) w)
    (hd : D ≤ G) (ha : a ∈ S) (hb : b ∈ S) (hr : D.Reachable a b) :
    Suppressed D a b w :=
  suppress hr (h.whole (hw h) hd ha hb hr)

/-- Apply the original rank promise once, before choosing arbitrary
deletions and pins. The wire bound applies per block in the surviving
chain and globally if the pins share an original block. -/
theorem Bounded.geometry (hw : Bounded (core G s t) w) (hd : D ≤ G)
    (ha : OnRoute G s t a) (hb : OnRoute G s t b) (hr : D.Reachable a b) :
    Bounded (core D a b) w ∧
    (∀ S u v, Passage D a b S u v → Suppressed D u v w) ∧
    (∀ S, Block (core G s t) S → a ∈ S → b ∈ S → Suppressed D a b w) ∧
    (∀ r, IsResistance D a b r → (D.dist a b : ℝ) ≤ (w+1:ℝ)*r) :=
  ⟨hw.inherit hd ha hb,fun _ _ _ h => h.suppressed (hw.inherit hd ha hb),
    fun _ h h₁ h₂ => h.suppressed hw hd h₁ h₂ hr,fun _ => hw.rank_distance hd ha hb⟩

end PathPrinting.Blocks
