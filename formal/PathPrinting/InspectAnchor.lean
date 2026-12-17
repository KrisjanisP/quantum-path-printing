module

public import PathPrinting.InspectOrder

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection
open SimpleGraph PathEnergy

variable {V : Type} [Fintype V] [DecidableEq V]
    {D T : SimpleGraph V} {a b : V} {p : T.Walk a b}

/-- Anchor each off-core component at its unique route vertex, when it has one. -/
theorem anchor (ht : T ≤ D) (hp : p.IsPath) :
    ∃ π : V → V, (∀ v ∈ p.support, π v = v) ∧
      ∀ f : V → ℝ, (∀ v, v ∉ p.support → f v = 0) →
        (∀ v ∈ kept (core D a b) a b, f v = 0) →
          energy D (f ∘ π) ≤ (p.edges.map (dropSq f)).sum := by
  classical
  let H := core D a b
  let R := D.deleteEdges H.edgeSet
  let A (v : V) := ∃ w, OnRoute D a b w ∧ R.Reachable v w
  let π (v : V) := if h : A v then h.choose else a
  have picked (v) (hv : A v) : OnRoute D a b (π v) ∧ R.Reachable v (π v) := by
    simpa only [π, dite_eq_left hv] using hv.choose_spec
  have fixed (v) (hv : OnRoute D a b v) : π v = v := by
    obtain ⟨hw, hr⟩ := picked v ⟨v, hv, Reachable.rfl⟩
    exact core_attachment hw hv hr.symm
  have constant (v w) (h : R.Reachable v w) : π v = π w := by
    by_cases hv : A v
    · obtain ⟨hv', hvR⟩ := picked v hv
      obtain ⟨hw', hwR⟩ := picked w ⟨π v, hv', h.symm.trans hvR⟩
      exact core_attachment hv' hw' (hvR.symm.trans (h.trans hwR))
    · have hw : ¬ A w := by
        rintro ⟨z, hz, hzR⟩
        exact hv ⟨z, hz, h.trans hzR⟩
      simp only [π, dite_eq_right hv, dite_eq_right hw]
  have route (v) (hv : v ∈ p.support) : OnRoute D a b v :=
    ⟨p.mapLe ht, hp.mapLe ht, by simpa only [Walk.support_mapLe_eq_support] using hv⟩
  have pathCore (e) (he : e ∈ p.edges) : e ∈ H.edgeSet :=
    core_edge.mpr
      ⟨p.mapLe ht, hp.mapLe ht, by simpa only [Walk.edges_mapLe_eq_edges] using he⟩
  -- At an unkept path vertex, the two path edges exhaust the core neighbors.
  have allEdges (v w) (hv : v ∈ p.support) (hk : v ∉ kept H a b) (he : H.Adj v w) :
      s(v, w) ∈ p.edges := by
    have hva : v ≠ a := fun h => hk (Or.inl h)
    have hvb : v ≠ b := fun h => hk (Or.inr (Or.inl h))
    have hd := unkept H a b v hk
    let l := p.takeUntil v hv
    let r := p.dropUntil v hv
    have hl : ¬ l.reverse.Nil := Walk.not_nil_of_ne hva
    have hr : ¬ r.Nil := Walk.not_nil_of_ne hvb
    have hleft : s(v, l.reverse.snd) ∈ l.edges := by
      have h := Walk.mk_start_snd_mem_edges hl
      rwa [Walk.edges_reverse, List.mem_reverse] at h
    have hright : s(v, r.snd) ∈ r.edges := Walk.mk_start_snd_mem_edges hr
    have hne : l.reverse.snd ≠ r.snd := by
      intro heq
      exact List.disjoint_left.mp (hp.isTrail.disjoint_edges_takeUntil_dropUntil hv)
        hleft (heq.symm ▸ hright)
    have hlp := p.edges_takeUntil_subset_edges hv hleft
    have hrp := p.edges_dropUntil_subset_edges hv hright
    by_cases heq : l.reverse.snd = w
    · simpa only [heq] using hlp
    · have heq' := next_eq_of_degree_le_two hd (H.mem_edgeSet.mp (pathCore _ hlp))
        (H.mem_edgeSet.mp (pathCore _ hrp)) he hne heq
      simpa only [heq'] using hrp
  refine ⟨π, fun v hv => fixed v (route v hv), ?_⟩
  intro f hout hkept
  have zero (v w) (he : H.Adj v w) (hm : s(v, w) ∉ p.edges) : f v = 0 := by
    by_cases hv : v ∈ p.support
    · by_cases hk : v ∈ kept H a b
      · exact hkept v hk
      · exact (hm (allEdges v w hv hk he)).elim
    · exact hout v hv
  have hsub : p.edges.toFinset ⊆ D.edgeFinset := by
    intro e he
    exact mem_edgeFinset.mpr (edgeSet_mono ht (p.edges_subset_edgeSet (List.mem_toFinset.mp he)))
  apply le_of_eq
  unfold energy
  rw [← List.sum_toFinset _ hp.isTrail.edges_nodup]
  calc
    _ = ∑ e ∈ p.edges.toFinset, dropSq (f ∘ π) e := by
      symm
      apply Finset.sum_subset hsub
      intro e he hm
      induction e using Sym2.ind with
      | _ v w =>
        by_cases hc : s(v, w) ∈ H.edgeSet
        · have hvw : H.Adj v w := H.mem_edgeSet.mp hc
          have hn : s(v, w) ∉ p.edges := fun h => hm (List.mem_toFinset.mpr h)
          have hn' : s(w, v) ∉ p.edges := by rwa [Sym2.eq_swap]
          simp [fixed v hvw.2.1, fixed w hvw.2.2, zero v w hvw hn, zero w v hvw.symm hn']
        · have hr : R.Adj v w := deleteEdges_adj.mpr ⟨mem_edgeFinset.mp he, hc⟩
          simp [constant v w hr.reachable]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e he
      have hm := List.mem_toFinset.mp he
      induction e using Sym2.ind with
      | _ v w =>
        have hvw : H.Adj v w := H.mem_edgeSet.mp (pathCore _ hm)
        simp only [dropSq_mk, Function.comp_apply, fixed v hvw.2.1, fixed w hvw.2.2]

end PathPrinting.Blocks.Inspection
