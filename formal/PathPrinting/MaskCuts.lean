module

public import PathPrinting.MaskSites

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin
open Kruskal SimpleGraph Finset

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {s t x y : V}
    {S : Set V} {w : ℕ}

/-- Select one absent edge per damaged wire, before the next mask.
When the gates are disconnected this set meets every simple crossing. -/
theorem barrier (hs : Passage G s t S x y) (hw : Bounded (core G s t) w)
    (hn : ¬ D.Reachable x y) :
    ∃ E : Finset (Sym2 V), E.card ≤ 3*w+1 ∧
      (∀ e ∈ E, e ∈ inside G S ∧ e ∉ D.edgeSet) ∧
      ∀ p : G.Walk x y, p.IsPath → ∃ e ∈ E, e ∈ p.edges := by
  classical
  let C := collect (cabling G x y)
  have pick (F : Set (Sym2 V)) : ∃ U : Finset (Sym2 V), U.card ≤ 1 ∧
      (∀ e ∈ U, e ∈ F ∧ e ∉ D.edgeSet) ∧ (¬ F ⊆ D.edgeSet → U.Nonempty) := by
    by_cases h : F ⊆ D.edgeSet
    · exact ⟨∅,by simp [h]⟩
    obtain ⟨e,he,hne⟩ := Set.not_subset.mp h
    exact ⟨{e},by simp [he,hne]⟩
  choose rep hr using pick
  refine ⟨C.biUnion rep,?_,?_,?_⟩
  · have hc : C.card ≤ 3*w+1 := (size_collect _).trans_le (hs.suppressed hw).count
    simpa only [mul_one] using (card_biUnion_le_card_mul C rep 1 (fun F _ => (hr F).1)).trans
      (Nat.mul_le_mul_right _ hc)
  · intro e he
    obtain ⟨F,hF,hm⟩ := mem_biUnion.mp he
    obtain ⟨he,hne⟩ := (hr F).2.1 e hm
    rw [← hs.edges]
    exact ⟨(wire_inside (H := core G x y) (mem_collect.mp hF)).2 he,hne⟩
  · intro p hp
    have bad : ¬ ∀ e ∈ p.edges, e ∈ D.edgeSet := fun h => hn (p.transfer D h).reachable
    obtain ⟨e,he,hne⟩ := by push Not at bad; exact bad
    have hc : e ∈ (core G x y).edgeSet := core_edge.mpr ⟨p,hp,he⟩
    obtain ⟨F,⟨hF,hm⟩,_⟩ := wire_partition.mp hc
    obtain ⟨f,hf⟩ := (hr F).2.2 (fun h => hne (h hm))
    exact ⟨f,mem_biUnion.mpr ⟨F,mem_collect.mpr hF,hf⟩,
      whole_wire le_rfl hp hF he hm _ ((hr F).2.1 f hf).1⟩

/-- One conditional test set for the whole chain. Each repaired
block requires a distinct newly present edge of this set. -/
theorem barriers (hw : Bounded (core G s t) w) (D : SimpleGraph V) :
    ∃ E : Finset (Sym2 V), E.card ≤ (closed G s t D).card * (3*w+1) ∧
      (∀ e ∈ E, e ∈ G.edgeSet ∧ e ∉ D.edgeSet) ∧
      ∀ (T : SimpleGraph V), T ≤ G → T.Reachable s t →
        ∀ S ∈ closed G s t D, ∃ e ∈ E, e ∈ inside G S ∧ e ∈ T.edgeSet := by
  classical
  let U := closed G s t D
  have pick (S : Set V) : ∃ F : Finset (Sym2 V), S ∈ U →
      F.card ≤ 3*w+1 ∧ (∀ e ∈ F, e ∈ G.edgeSet ∧ e ∉ D.edgeSet) ∧
      ∀ (T : SimpleGraph V), T ≤ G → T.Reachable s t →
        ∃ e ∈ F, e ∈ inside G S ∧ e ∈ T.edgeSet := by
    by_cases h : S ∈ U
    · obtain ⟨x,y,hs,hn⟩ := in_closed.mp h
      obtain ⟨F,hc,hf,hp⟩ := barrier hs hw hn
      refine ⟨F,fun _ => ⟨hc,fun e he => ⟨(hf e he).1.1,(hf e he).2⟩,?_⟩⟩
      intro T ht hr
      obtain ⟨p,h⟩ := hr.exists_isPath
      obtain ⟨q,hq,_⟩ := block_walk hs ht h
      obtain ⟨e,he,hm⟩ := hp (q.mapLe ht) (hq.mapLe ht)
      rw [Walk.edges_mapLe_eq_edges] at hm
      exact ⟨e,he,(hf e he).1,q.edges_subset_edgeSet hm⟩
    · exact ⟨∅,fun h' => (h h').elim⟩
  choose rep hr using pick
  refine ⟨U.biUnion rep,card_biUnion_le_card_mul _ _ _ (fun S h => (hr S h).1),?_,?_⟩
  · intro e he
    obtain ⟨S,hS,he⟩ := mem_biUnion.mp he
    exact (hr S hS).2.1 e he
  · intro T ht hst S hs
    obtain ⟨e,he,h⟩ := (hr S hs).2.2 T ht hst
    exact ⟨e,mem_biUnion.mpr ⟨S,hs,he⟩,h⟩

end PathPrinting.Blocks.Thin
