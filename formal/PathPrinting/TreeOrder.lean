module

public import PathPrinting.TreeFork
public import PathPrinting.CoreLead

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph

variable {V : Type*} {T : SimpleGraph V} {x y z m u v : V}

theorem OnRoute.must (h : OnRoute T x y z) (ht : T.IsAcyclic) : Leads T x z y := by
  classical
  intro p
  exact p.support_bypass_subset_support ((on_unique ht p.bypass_isPath).mp h)

theorem OnRoute.reach (h : OnRoute T x y z) : T.Reachable x y := by
  obtain ⟨p,_⟩ := h
  exact p.reachable

theorem Leads.trans (h : Leads T x m z) (g : Leads T x z u) : Leads T x m u := by
  intro p
  obtain ⟨l,r,he⟩ := Walk.mem_support_iff_exists_append.mp (g p)
  rw [he,Walk.mem_support_append_iff]
  exact Or.inl (h l)

theorem Leads.on (h : Leads T x z u) (hr : T.Reachable x u) : OnRoute T x u z := by
  obtain ⟨p,hp⟩ := hr.exists_isPath
  exact ⟨p,hp,h p⟩

/-- The median with the clipped segment x-z equals its final vertex
exactly when the path to the third pin passes through z. -/
theorem Median.at_end (h : Median T x z u m) (ht : T.IsAcyclic) :
    m = z ↔ Leads T x z u := by
  refine ⟨fun he => he ▸ h.2.1.must ht,fun hl => ?_⟩
  have hr := h.2.1.reach
  obtain ⟨l,pl⟩ := h.1.reach.exists_isPath
  obtain ⟨r,pr⟩ := h.2.2.reach.exists_isPath
  exact (median ht l.reachable hr).unique h
    ⟨⟨l,pl,l.end_mem_support⟩,hl.on hr,⟨r,pr,r.start_mem_support⟩⟩

theorem Median.divides (ht : T.IsAcyclic) (h : Median T x z u m) (hne : m ≠ z)
    (g : Median T x z v z) : OnRoute T u v z := by
  have hu := mt (h.at_end ht).mpr hne
  have hv := (g.at_end ht).mp rfl
  obtain ⟨p,hp⟩ := (h.2.1.reach.symm.trans g.2.1.reach).exists_isPath
  refine ⟨p,hp,?_⟩
  by_contra hn
  apply hu
  intro q
  exact ((Walk.mem_support_append_iff _ _).mp (hv (q.append p))).resolve_right hn

end PathPrinting.Blocks
