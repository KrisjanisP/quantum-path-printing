module

public import PathPrinting.Challenges

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph Hash
variable {V : Type} {G : SimpleGraph V} (Q : CutPlan G)
  {σ : Q.Seeds} {i : ℕ} {D : Finset (Fin Q.L)} {S : Set (Sym2 V)}
  {x y : V}

/-- In the ambient forest even a path whose endpoints are both off
the route meets the new cuts as soon as its length reaches H. -/
theorem blocked (hQ : Q.Valid) (hg : Q.Good σ) (hi : i ≤ Q.m)
    (hd : 2*D.card < Q.L) (p : G.Walk x y) (hp : p.IsPath) (hl : Q.H i ≤ p.length) :
    ∃ e ∈ p.edges, e ∈ Q.cuts σ i D := by
  classical
  let w := p.take (Q.H i)
  have hw : w.IsSubwalk p := p.isSubwalk_take _
  have hw' : w.IsPath := Walk.isPath_of_isSubwalk hw hp
  have hwlen : w.length = Q.H i := by simp [w, min_eq_left hl]
  let a : Q.Challenge := .inl (⟨i,Nat.lt_succ_of_le hi⟩,x,p.getVert (Q.H i))
  have hlt : (D ∪ Q.offenders σ a).card < Q.L :=
    lt_of_le_of_lt (Finset.card_union_le _ _) (by have := hg a; omega)
  have hne : ¬ ∀ j, j ∈ D ∪ Q.offenders σ a := by
    intro h
    have hc := Finset.card_le_card (show Finset.univ ⊆ D ∪ Q.offenders σ a from fun j _ => h j)
    simp at hc
    omega
  obtain ⟨j,hj⟩ := not_forall.mp hne
  have hnot := not_or.mp (mt Finset.mem_union.mpr hj)
  have hm : σ j ∉ Q.missed i x (p.getVert (Q.H i)) :=
    fun h => hnot.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  rw [Q.missed_eq hQ w hw' i hwlen] at hm
  have hn : hits (Q.segment w) (Q.bucket i) (σ j) ≠ 0 :=
    fun h => hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  obtain ⟨e,he,hh⟩ := (Q.mem_hit w σ i j).mp
    (lt_of_le_of_ne (by unfold hits; positivity) (Ne.symm hn))
  exact ⟨e,hw.edges_subset he,j,hnot.1,hh⟩

lemma short (hQ : Q.Valid) (hg : Q.Good σ) (hi : i ≤ Q.m)
    (hd : 2*D.card < Q.L) (hs : Q.cuts σ i D ⊆ S)
    (p : G.Walk x y) (hp : p.IsPath) (hr : (G.deleteEdges S).Reachable x y) :
    p.length < Q.H i := by
  by_contra! h
  obtain ⟨e,he,hc⟩ := Q.blocked hQ hg hi hd p hp h
  exact (reachable_deleteEdges_iff_path_avoids hQ.forest _ hp S).mp hr e he (hs hc)

/-- Track a certificate at *every* vertex of the surviving piece,
so any subsequent child may choose its own anchor. -/
theorem descent (hQ : Q.Valid) (hg : Q.Good σ)
    (p : G.Walk x y) (hp : Q.Piece σ i D S p) :
    i ≤ Q.m ∧ p.IsSubwalk Q.route ∧ Q.cuts σ i D ⊆ S ∧
    (∀ v ∈ p.support, D ⊆ Q.offenders σ (.inr v)) ∧
    2 * D.card < Q.L ∧ p.length < Q.H i := by
  classical
  induction hp with
  | root h =>
    have hd : 2*(∅ : Finset (Fin Q.L)).card < Q.L := by simpa using hQ.positions
    exact ⟨Nat.zero_le _,Q.route.isSubwalk_rfl,Set.Subset.rfl,fun _ _ => Finset.empty_subset _,hd,
      Q.short hQ hg (Nat.zero_le _) hd Set.Subset.rfl _ hQ.path h⟩
  | @child i D S x y a b p w _ hi hw hr ih =>
    obtain ⟨_,hpr,_,hanc,_,hl⟩ := ih
    have hwr := hw.trans hpr
    have hnext (v : V) (hv : v ∈ w.support) :
        Q.disable σ i p D ⊆ Q.offenders σ (.inr v) := by
      have hv' := hw.support_subset hv
      intro j hj
      rcases Finset.mem_union.mp hj with hd|h
      · exact hanc v hv' hd
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Q.crowded_of_disabled hQ σ p hpr i hi hl.le v hv' j (Finset.mem_filter.mp h).2⟩
    have hd : 2*(Q.disable σ i p D).card < Q.L :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Finset.card_le_card
        (hnext a w.start_mem_support))) (hg _)
    exact ⟨hi,hwr,Set.subset_union_right,hnext,hd,
      Q.short hQ hg hi hd Set.subset_union_right w (Walk.isPath_of_isSubwalk hwr hQ.path) hr⟩

theorem safe (hQ : Q.Valid) (hg : Q.Good σ) : Q.Safe σ := by
  intro i D S x y p hp
  obtain ⟨hi,_,hs,_,hd,hl⟩ := Q.descent hQ hg p hp
  refine ⟨hd,hl,?_⟩
  intro a b hr
  obtain ⟨w,hw⟩ := hr.exists_walk_length_eq_dist
  let r := w.mapLe (G.deleteEdges_le S)
  have hpath : r.IsPath := (w.isPath_of_length_eq_dist hw).mapLe _
  have h := Q.short hQ hg hi hd hs r hpath hr
  simpa [r,hw] using h

end PathPrinting.Forest.CutPlan
