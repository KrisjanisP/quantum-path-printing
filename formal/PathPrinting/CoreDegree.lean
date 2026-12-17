module

public import PathPrinting.CoreEdges
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {s t x : V}

/-- The two sides of a simple terminal path supply distinct core neighbors at an interior vertex. -/
theorem core_two_neighbors (hx : OnRoute G s t x) (hxs : x ≠ s) (hxt : x ≠ t) :
    ∃ a b, (core G s t).Adj x a ∧ (core G s t).Adj x b ∧ a ≠ b := by
  classical
  obtain ⟨p,hp,hpx⟩ := hx
  let l := p.takeUntil x hpx
  let r := p.dropUntil x hpx
  have hl : ¬ l.reverse.Nil := Walk.not_nil_of_ne hxs
  have hr : ¬ r.Nil := Walk.not_nil_of_ne hxt
  have ha : l.reverse.snd ∈ l.support := by
    simpa only [Walk.support_reverse, List.mem_reverse] using
      List.mem_of_mem_tail (Walk.snd_mem_tail_support hl)
  have hb : r.snd ∈ r.support := List.mem_of_mem_tail (Walk.snd_mem_tail_support hr)
  have hxa := Walk.adj_snd hl
  have hxb := Walk.adj_snd hr
  refine ⟨l.reverse.snd,r.snd,⟨hxa,⟨p,hp,hpx⟩,⟨p,hp,p.support_takeUntil_subset_support hpx ha⟩⟩,
    ⟨hxb,⟨p,hp,hpx⟩,⟨p,hp,p.support_dropUntil_subset_support hpx hb⟩⟩,?_⟩
  intro heq
  have hp_split : (l.append r).IsPath := (p.take_spec hpx).symm ▸ hp
  exact hxa.ne (eq_join_of_mem_support l r hp_split ha (heq.symm ▸ hb)).symm

attribute [local instance] Classical.propDecidable

variable [Fintype V]

theorem core_two (hx : OnRoute G s t x) (hxs : x ≠ s) (hxt : x ≠ t) :
    2 ≤ (core G s t).degree x := by
  rw [← card_neighborFinset_eq_degree]
  obtain ⟨a,b,ha,hb,hab⟩ := core_two_neighbors hx hxs hxt
  exact Finset.one_lt_card_iff.mpr
    ⟨a,b,(mem_neighborFinset _ _ _).mpr ha,(mem_neighborFinset _ _ _).mpr hb,hab⟩

theorem core_zero (hx : ¬ OnRoute G s t x) : (core G s t).degree x = 0 := by
  exact (degree_eq_zero _ _).mpr fun _ h => hx h.2.1

theorem core_pos (hne : s ≠ t) (hx : OnRoute G s t x) : 1 ≤ (core G s t).degree x := by
  apply (degree_pos_iff_exists_adj _ _).mpr
  obtain ⟨p,hp,hpx⟩ := hx
  by_cases hxt : x = t
  · subst x
    have hn : ¬ p.reverse.Nil := Walk.not_nil_of_ne hne.symm
    have hm : p.reverse.snd ∈ p.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using
        List.mem_of_mem_tail (Walk.snd_mem_tail_support hn)
    exact ⟨_,Walk.adj_snd hn,⟨p,hp,hpx⟩,⟨p,hp,hm⟩⟩
  · classical
    let r := p.dropUntil x hpx
    have hn : ¬ r.Nil := Walk.not_nil_of_ne hxt
    have hm := List.mem_of_mem_tail (Walk.snd_mem_tail_support hn)
    exact ⟨_,Walk.adj_snd hn,⟨p,hp,hpx⟩,⟨p,hp,p.support_dropUntil_subset_support hpx hm⟩⟩

end PathPrinting.Blocks
