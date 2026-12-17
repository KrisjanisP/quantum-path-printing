module

public import PathPrinting.TreeCharge
public import PathPrinting.KruskalIndex

@[expose] public section
namespace PathPrinting.Blocks.Kruskal
open SimpleGraph

variable {V : Type} [Fintype V] {G T : SimpleGraph V} {x y u v a b : V}
    {S : Set V} {f : V → ℝ} {Q : T.Walk x y} {L : ℕ}

theorem bracket (ht : T ≤ G) (hp : Q.IsPath) (hl : Q.length ≤ L)
    (hj : Jump (Label f) Q (u,v)) (ha : Reached G T x y u S L (some a))
    (hb : Reached G T y x v S L (some b)) :
    a ∈ S ∧ b ∈ S ∧ ∃ i k j, (Q.mapLe ht).getVert i = a ∧
      (Q.mapLe ht).getVert j = b ∧ Crossing (Q.mapLe ht) f L i k j := by
  obtain ⟨a',hSa,hea,hstopa,hleada⟩ := ha
  obtain ⟨b',hSb,heb,hstopb,hleadb⟩ := hb
  have ea := Option.some.inj hea
  have eb := Option.some.inj heb
  subst a' b'
  obtain ⟨k,hk,hu,hv⟩ := hj.index
  have hpre : a ∈ (Q.take k).support := by
    simpa only [Walk.support_copy] using hleada ((Q.take k).copy rfl hu)
  have hsuf : b ∈ (Q.drop (k+1)).support := by
    simpa only [Walk.support_copy,Walk.support_reverse,List.mem_reverse] using
      hleadb ((Q.drop (k+1)).reverse.copy rfl hv)
  obtain ⟨i,hi,hib⟩ := Walk.mem_support_iff_exists_getVert.mp
    ((Q.isSubwalk_take k).support_subset hpre)
  obtain ⟨j,hj',hjb⟩ := Walk.mem_support_iff_exists_getVert.mp
    ((Q.isSubwalk_drop (k+1)).support_subset hsuf)
  have hik := initial_index hp hib hk.le (hi.symm ▸ hpre)
  have hkj := final_index hp hjb (Nat.succ_le_of_lt hk) (hj'.symm ▸ hsuf)
  have hget (n : ℕ) : (Q.mapLe ht).getVert n = Q.getVert n := by
    rw [Walk.mapLe,Walk.getVert_map]
    rfl
  refine ⟨hSa,hSb,i,k,j,(hget i).trans hi,(hget j).trans hj',?_⟩
  apply crossing_of_labels (hp.mapLe ht) (by rwa [Walk.length_mapLe]) hik
    (Nat.lt_of_succ_le hkj) (by rwa [Walk.length_mapLe])
  · simpa only [hget,hu] using hj.1
  · simpa only [hget,hv] using hj.2.1
  · simpa only [hget,hi] using hstopa
  · simpa only [hget,hj'] using hstopb.flip

end PathPrinting.Blocks.Kruskal
