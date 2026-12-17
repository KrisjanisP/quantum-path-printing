module

public import PathPrinting.CallTable

@[expose] public section
namespace PathPrinting.Forest.CutPlan.Answers

open SimpleGraph Hash Direction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G}
  {σ : Q.Seeds} {r L : ℕ} {R : Answers V r L} {f : V ↪ Bits r}
  {c : V → ℕ} {τ : Fin L → Seed r} {x y : V}

theorem Correct.path (h : R.Correct σ f c τ) (hQ : Q.Valid) (i : ℕ)
    (hi : i ≤ Q.m) (hx : x ∈ Q.route.support) (P : Sym2 V → Bool)
    (p : G.Walk x y) (hp : p.IsPath) (hy : (Q.graph σ x i).Reachable x y) :
    R.first i (Q.graph σ x i) P x y = Forest.scan P p := by
  classical
  obtain ⟨q⟩ := hy
  have he : p = q.bypass.mapLe (G.deleteEdges_le _) :=
    Subtype.mk.inj (hQ.forest.subsingleton_path x y |>.elim
      ⟨p,hp⟩ ⟨_,q.bypass_isPath.mapLe _⟩)
  rw [h.scan i hi x hx P q.bypass q.bypass_isPath, he]
  exact (scan_lift (show Q.graph σ x i ≤ G from G.deleteEdges_le _) P q.bypass).symm

theorem Correct.scans (h : R.Correct σ f c τ) (hQ : Q.Valid) (i : ℕ)
    (hi : i ≤ Q.m) (p : G.Walk x y) (hp : Q.Interval σ i p)
    (k : ℕ) (hk : i ≤ k) (P : Sym2 V → Bool) :
    Scans p P (R.first i (Q.filterAt σ (Q.stamps σ x k) i) P) := by
  rw [Q.filterAt_eq σ x hk]
  intro a b w hw
  have ha := (hp.support a).mp (hw.support_subset w.start_mem_support)
  have hb := (hp.support b).mp (hw.support_subset w.end_mem_support)
  have hab : (Q.graph σ a i).Reachable a b := by
    rw [← Q.graph_eq σ i ha.2]
    exact ha.2.symm.trans hb.2
  rw [Q.graph_eq σ i ha.2]
  exact h.path hQ i hi ha.1 P w (Walk.isPath_of_isSubwalk hw
    (Walk.isPath_of_isSubwalk hp.sub hQ.path)) hab

omit [Fintype V] in
theorem route_target (hQ : Q.Valid) (hx : x ∈ Q.route.support) :
    ∃ q : G.Walk x Q.target, q.IsPath := by
  classical
  exact ⟨Q.route.dropUntil x hx,
    Walk.isPath_of_isSubwalk (Q.route.isSubwalk_dropUntil hx) hQ.path⟩

end PathPrinting.Forest.CutPlan.Answers
