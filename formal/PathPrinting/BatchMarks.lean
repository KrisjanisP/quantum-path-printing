module

public import PathPrinting.BypassReading
public import PathPrinting.Bypass

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph GraphFlow Flow
open scoped GraphFlow

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}
  {N : Net V G.edgeSet} {w : G.Walk x y} {F : G.edgeSet → ℝ}
  {e : G.edgeSet} {H : ℝ}

theorem mark_flow (hN : IsOrientation G N) (hw : w.IsPath) (hl : 0 < w.length)
    (he : e ∈ costlyEdges w) :
    ∃ t, UnitFlow N x y t ∧ energy t = (w.length : ℝ) ∧
      (t e = 1 ∨ t e = -1) ∧ Mark N x y t e := by
  classical
  rw [costlyEdges_eq N hN w hw hl] at he
  obtain ⟨hmem,hmark⟩ := (Finset.mem_filter.mp he).2
  obtain ⟨t,ht,hte,hs,hv⟩ := exists_path_flow G N hN w hw
  refine ⟨t,ht,hte,(hv e).resolve_left ((hs e).mpr hmem),?_⟩
  intro f hf hz
  rw [hte]
  exact hmark _ hf hz

theorem mark_current (hN : IsOrientation G N) (hw : w.IsPath) (hl : 0 < w.length)
    (hF : Electric N x y F) (he : e ∈ costlyEdges w) : 1/2 ≤ |F e| := by
  obtain ⟨t,ht,_,hs,hm⟩ := mark_flow hN hw hl he
  exact marked_current_abs ht hs hF hm

omit [Fintype V] in
theorem endpoints_ne (hN : IsOrientation G N) (e : G.edgeSet) : N.tail e ≠ N.head e := by
  have hadj : G.Adj (N.tail e) (N.head e) := by
    change s(N.tail e,N.head e) ∈ G.edgeSet
    rw [hN]
    exact e.property
  exact hadj.ne

/-- All marked edges have capped bypass at least the deficit. For a
finite bypass, pass the lower bound through *all* avoiding unit flows;
there is no need to change the orientation or identify the minimizer. -/
theorem mark_bypass (hN : IsOrientation G N) (hw : w.IsPath) (hl : 0 < w.length)
    (hF : Electric N x y F) (he : e ∈ costlyEdges w) (hH : (w.length:ℝ) ≤ H)
    {r : Option ℝ}
    (hr : BypassValue (G.deleteEdges {e.val}) (N.tail e) (N.head e) r) :
    (w.length:ℝ) - energy F ≤ cappedBypass H r := by
  have hcap : (w.length:ℝ) - energy F ≤ H := by linarith [energy_nonneg F]
  cases r with
  | none => exact hcap
  | some v =>
    refine le_min hcap ?_
    by_cases hp : 0 < (w.length:ℝ) - energy F - 1
    · have hge : ResistanceGE (G.deleteEdges {e.val}) (N.tail e) (N.head e)
          ((w.length:ℝ) - energy F - 1) := by
        apply (resistanceGE_delete_iff G N hN (endpoints_ne hN e) hp e).mpr
        intro z hz hze
        obtain ⟨g,hg,hge,u,hu⟩ := exists_electric_deleted e hz hze
        have hdel : Deleted N (N.tail e) (N.head e) e g u := ⟨hg,hge,hu⟩
        obtain ⟨t,_,hte,_,hm⟩ := mark_flow hN hw hl he
        obtain ⟨p,hp⟩ := hF.2
        have hb := marked_bypass_upper hF.1 hp hdel hm
        linarith [deleted_residual hdel hz hze,energy_nonneg (fun i => z i - g i)]
      have hh := hr.2.2 _ hge
      linarith
    · linarith [hr.1]

end PathPrinting.Electrical
