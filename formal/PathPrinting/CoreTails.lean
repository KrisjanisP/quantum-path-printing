module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {s t x y : V}

def OnRoute (G : SimpleGraph V) (s t x : V) : Prop :=
  ∃ p : G.Walk s t, p.IsPath ∧ x ∈ p.support

def Tails (G : SimpleGraph V) (s t x y : V) : Prop :=
  ∃ (l : G.Walk s x) (r : G.Walk y t), l.IsPath ∧ r.IsPath ∧
    l.support.Disjoint r.support ∧ (∀ z ∈ l.support, OnRoute G s t z) ∧
    (∀ z ∈ r.support, OnRoute G s t z)

theorem eq_join_of_mem_support {a b c z : V}
    (l : G.Walk a b) (r : G.Walk b c) (h : (l.append r).IsPath)
    (hl : z ∈ l.support) (hr : z ∈ r.support) : z = b := by
  rcases (r.mem_support_iff).mp hr with he | ht
  · exact he
  · exact False.elim (List.disjoint_left.mp ((l.isPath_append r).mp h).2.2 hl ht)

/-- Truncate as soon as the current vertex belongs to the target list. -/
theorem first_contact {a b : V} (S : List V) (w : G.Walk a b) :
    b ∈ S → ∃ c ∈ S, ∃ k : G.Walk a c, k.support ⊆ w.support ∧
      ∀ z ∈ k.support, z ∈ S → z = c := by
  classical
  induction w with
  | nil =>
    intro hb
    exact ⟨_, hb, .nil, by intro z hz; exact hz, by simp⟩
  | @cons a b e hab w ih =>
    intro he
    by_cases ha : a ∈ S
    · refine ⟨a, ha, .nil, ?_, by simp⟩
      intro z hz
      rcases Walk.mem_support_nil_iff.mp hz with rfl
      exact (w.cons hab).start_mem_support
    · obtain ⟨c, hc, k, hk, hfirst⟩ := ih he
      refine ⟨c, hc, k.cons hab, ?_, ?_⟩
      · intro z hz
        simp only [Walk.support_cons, List.mem_cons] at hz ⊢
        exact hz.imp id (fun hz => hk hz)
      · intro z hz hzS
        simp only [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact (ha hzS).elim
        · exact hfirst z hz hzS

theorem disjoint_tails (hx : OnRoute G s t x) (hy : OnRoute G s t y) (hne : x ≠ y) :
    Tails G s t x y ∨ Tails G s t y x := by
  classical
  obtain ⟨p, hp, hpx⟩ := hx
  obtain ⟨q, hq, hqy⟩ := hy
  let l := p.takeUntil x hpx
  let r := p.dropUntil x hpx
  have hp_split : l.append r = p := p.take_spec hpx
  have hl_sub : l.support ⊆ p.support := p.support_takeUntil_subset_support hpx
  have hr_sub : r.support ⊆ p.support := p.support_dropUntil_subset_support hpx
  have hpin {z : V} (hl : z ∈ l.support) (hr : z ∈ r.support) : z = x :=
    eq_join_of_mem_support l r (hp_split.symm ▸ hp) hl hr
  -- At least one of the two directions along q from y avoids x.
  obtain ⟨e, w, he, hwq, hwx⟩ :
      ∃ (e : V) (w : G.Walk y e), e ∈ p.support ∧ w.support ⊆ q.support ∧
        x ∉ w.support := by
    let a := q.takeUntil y hqy
    let b := q.dropUntil y hqy
    by_cases ha : x ∈ a.support
    · refine ⟨t, b, p.end_mem_support, q.support_dropUntil_subset_support hqy, ?_⟩
      intro hb
      exact hne (eq_join_of_mem_support a b ((q.take_spec hqy).symm ▸ hq) ha hb)
    · refine ⟨s, a.reverse, p.start_mem_support, ?_, ?_⟩
      · intro z hz
        exact q.support_takeUntil_subset_support hqy (by simpa [Walk.support_reverse] using hz)
      · simpa [Walk.support_reverse] using ha
  obtain ⟨c, hc, k, hkw, hfirst⟩ := first_contact p.support w he
  have hcx : c ≠ x := fun h => hwx (h ▸ hkw k.end_mem_support)
  have hk_route (z : V) (hz : z ∈ k.support) : OnRoute G s t z := ⟨q, hq, hwq (hkw hz)⟩
  rw [← hp_split, Walk.mem_support_append_iff] at hc
  rcases hc with hc | hc
  · let d := (l.takeUntil c hc).append k.reverse
    right
    refine ⟨d.bypass, r, d.bypass_isPath, hp.dropUntil hpx, ?_, ?_,
      fun z hz => ⟨p, hp, hr_sub hz⟩⟩
    · apply List.disjoint_left.mpr
      intro z hz hrz
      rcases (Walk.mem_support_append_iff _ _).mp (d.support_bypass_subset_support hz)
        with hlz | hkz
      · have hlz' := l.support_takeUntil_subset_support hc hlz
        have hzx := hpin hlz' hrz
        have hnot : x ∉ (l.takeUntil c hc).support :=
          Walk.endpoint_notMem_support_takeUntil (hp.takeUntil hpx) hc hcx.symm
        exact hnot (hzx ▸ hlz)
      · have hzc := hfirst z (by simpa [Walk.support_reverse] using hkz) (hr_sub hrz)
        exact hcx (hpin hc (hzc ▸ hrz))
    · intro z hz
      rcases (Walk.mem_support_append_iff _ _).mp (d.support_bypass_subset_support hz)
        with hlz | hkz
      · exact ⟨p, hp, hl_sub (l.support_takeUntil_subset_support hc hlz)⟩
      · exact hk_route z (by simpa [Walk.support_reverse] using hkz)
  · let d := k.append (r.dropUntil c hc)
    left
    refine ⟨l, d.bypass, hp.takeUntil hpx, d.bypass_isPath, ?_,
      fun z hz => ⟨p, hp, hl_sub hz⟩, ?_⟩
    · apply List.disjoint_left.mpr
      intro z hlz hz
      rcases (Walk.mem_support_append_iff _ _).mp (d.support_bypass_subset_support hz)
        with hkz | hrz
      · have hzc := hfirst z hkz (hl_sub hlz)
        exact hcx (hpin (hzc ▸ hlz) hc)
      · have hzx := hpin hlz (r.support_dropUntil_subset_support hc hrz)
        exact hcx (eq_join_of_mem_support (r.takeUntil c hc) (r.dropUntil c hc)
          ((r.take_spec hc).symm ▸ hp.dropUntil hpx)
          (r.takeUntil c hc).start_mem_support (hzx ▸ hrz)).symm
    · intro z hz
      rcases (Walk.mem_support_append_iff _ _).mp (d.support_bypass_subset_support hz)
        with hkz | hrz
      · exact hk_route z hkz
      · exact ⟨p, hp, hr_sub (r.support_dropUntil_subset_support hc hrz)⟩

end PathPrinting.Blocks
