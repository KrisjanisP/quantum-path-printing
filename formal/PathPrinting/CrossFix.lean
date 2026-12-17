module

public import PathPrinting.CrossTest
public import PathPrinting.WireAvoid

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph GraphFlow

variable {V : Type} [Fintype V] {G D : SimpleGraph V} {s t x y a b z : V}
    {L H : ℝ} {w : ℕ} {S : Set V}

theorem Test.stop (h : Test (puncture G z) x y (128*L) false) (hl : 0 < L) :
    Stop G x y z L := by
  obtain ⟨r,hr,u,hu,he⟩ := h
  exact Or.inr (Or.inr ⟨u,hu,(mul_le_mul_of_nonneg_right
    (by linarith : 100*L ≤ r) (PathEnergy.energy_nonneg _ _)).trans he⟩)

theorem Test.short (h : Test D x y H true) (hw : Bounded (core G s t) w)
    (hd : D ≤ G) (hx : OnRoute G s t x) (hy : OnRoute G s t y) :
    D.Reachable x y ∧ (D.dist x y : ℝ) ≤ ((w:ℝ)+1)*(2*H) := by
  refine ⟨h.yes,?_⟩
  obtain ⟨_,hr,hr'⟩ := h
  exact (hw.rank_distance hd hx hy hr).trans (mul_le_mul_of_nonneg_left hr' (by positivity))

/-- Every positive first comparison in this block is covered by the
same preselected family. If it survives the restoration, the second
comparison cannot fail. -/
theorem Passage.backups (h : Passage G x y S a b) (hw : Bounded (core G x y) w) (L : ℝ) :
    ∃ W : Set (G.Walk x y), W.Finite ∧ W.ncard ≤ 5*w+3 ∧
      (∀ p ∈ W, p.IsPath ∧ (p.length : ℝ) ≤ (w+1:ℝ)*(2*(128*L))) ∧
      ∀ D : SimpleGraph V, (∀ p ∈ W, ∀ e ∈ p.edges, e ∈ D.edgeSet) →
        ∀ z ∈ S, x ≠ z → y ≠ z → Test (puncture G z) x y (128*L) true →
          ∀ H, (w+1:ℝ)*(2*(128*L)) ≤ H →
            ∀ b, Test (puncture D z) x y H b → b = true := by
  obtain ⟨W,hW,hn,hs,hc⟩ := h.witnesses hw (2*(128*L))
  refine ⟨W,hW,hn,hs,?_⟩
  intro D hd z hz hx hy ht H hH b hb
  obtain ⟨p,hp,ha⟩ := hc z ⟨hz,hx,hy,ht⟩
  have he : ∀ e ∈ p.edges, e ∈ (puncture D z).edgeSet := by
    intro e he
    rw [puncture,edgeSet_deleteEdges]
    exact ⟨hd p hp e he,fun hm => ha (Walk.mem_support_of_mem_edges he hm)⟩
  exact hb.forced (p.transfer _ he) (by rw [Walk.length_transfer]; exact (hs p hp).2.trans hH)

end PathPrinting.Blocks
