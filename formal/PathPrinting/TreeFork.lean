module

public import PathPrinting.CoreEdges

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph

variable {V : Type*} {T : SimpleGraph V} {a b c m : V}

def Median (T : SimpleGraph V) (a b c m : V) : Prop :=
  OnRoute T a b m ∧ OnRoute T a c m ∧ OnRoute T b c m

theorem on_unique (ht : T.IsAcyclic) {p : T.Walk a b} (hp : p.IsPath) :
    OnRoute T a b m ↔ m ∈ p.support := by
  constructor
  · rintro ⟨q, hq, hm⟩
    have he : q = p := Subtype.mk.inj ((ht.subsingleton_path a b).elim ⟨q, hq⟩ ⟨p, hp⟩)
    exact he ▸ hm
  · exact fun hm => ⟨p, hp, hm⟩

theorem median (ht : T.IsAcyclic) (hab : T.Reachable a b) (hac : T.Reachable a c) :
    ∃! m, Median T a b c m := by
  classical
  obtain ⟨p, hp⟩ := hab.exists_isPath
  obtain ⟨q⟩ := hac.symm
  obtain ⟨m, hm, k, _, hfirst⟩ := first_contact p.support q p.start_mem_support
  let l := p.takeUntil m hm
  let r := p.dropUntil m hm
  have hl_sub : l.support ⊆ p.support := p.support_takeUntil_subset_support hm
  have hr_sub : r.support ⊆ p.support := p.support_dropUntil_subset_support hm
  have hp_split : (l.append r).IsPath := (p.take_spec hm).symm ▸ hp
  -- The bypass of the first-contact walk still meets p only at m.
  let w := k.bypass
  have hmeet (z : V) (hw : z ∈ w.support) (hz : z ∈ p.support) : z = m :=
    hfirst z (k.support_bypass_subset_support hw) hz
  have hca : (w.append l.reverse).IsPath :=
    join_simple k.bypass_isPath (hp.takeUntil hm).reverse
      (fun z hz hj => hmeet z hz (hl_sub (by simpa only [Walk.support_reverse, List.mem_reverse]
        using hj)))
  have hcb : (w.append r).IsPath :=
    join_simple k.bypass_isPath (hp.dropUntil hm)
      (fun z hz hj => hmeet z hz (hr_sub hj))
  refine ⟨m, ⟨⟨p, hp, hm⟩, (on_unique ht hca.reverse).mpr ?_,
    (on_unique ht hcb.reverse).mpr ?_⟩, ?_⟩
  · simp only [Walk.support_reverse, List.mem_reverse, Walk.mem_support_append_iff]
    exact Or.inl w.end_mem_support
  · simp only [Walk.support_reverse, List.mem_reverse, Walk.mem_support_append_iff]
    exact Or.inl w.end_mem_support
  · intro z hz
    have hzp := (on_unique ht hp).mp hz.1
    have hza := (on_unique ht hca.reverse).mp hz.2.1
    have hzb := (on_unique ht hcb.reverse).mp hz.2.2
    simp only [Walk.support_reverse, List.mem_reverse, Walk.mem_support_append_iff] at hza hzb
    rcases hza with hw | hl
    · exact hmeet z hw hzp
    rcases hzb with hw | hr
    · exact hmeet z hw hzp
    exact eq_join_of_mem_support l r hp_split hl hr

end PathPrinting.Blocks
