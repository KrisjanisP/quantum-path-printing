module

public import PathPrinting.SlotMinimum

@[expose] public section
noncomputable section

namespace PathPrinting.Slots
open scoped BigOperators RealInnerProductSpace

lemma Layout.coincident_orthogonal {V E D : Type} [Fintype E] [Fintype D]
    (L : Layout V Bool E D) (h α : ℝ) (hp : L.pin true = L.pin false)
    (f : V → ℝ) :
    ⟪start E D α (signs (-1)), L.lift h α f⟫ = 0 := by
  classical
  simp [PiLp.inner_apply, Fintype.sum_sum_type, start, Layout.lift,
    Layout.owner, Layout.isAux, signs, hp]

theorem Layout.coincident_fixed {V E D : Type} [Fintype E] [Fintype D]
    (L : Layout V Bool E D) (h α : ℝ) (T : Set V)
    (hp : L.pin true = L.pin false) :
    Reflection.walkCLM (edgeProjector Bool E D) (L.vertexProjector h α T)
      (start E D α (signs (-1))) = start E D α (signs (-1)) := by
  let P := L.vertexProjector h α T
  let w := start E D α (signs (-1))
  obtain ⟨f, _, hf⟩ := (L.vertex_fixed h α T (P.map w)).1 (P.idem w)
  have ho : ⟪w, P.map w⟫ = 0 := by
    rw [← hf]
    exact L.coincident_orthogonal h α hp f
  have hn : ‖P.map w‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, Reflection.projector_inner, ho]
  have hz : P.map w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
  rw [Reflection.walkCLM_apply]
  change Reflection.walk (edgeProjector Bool E D) P w = w
  simp [Reflection.walk, Reflection.reflect, hz, start_fixed, w, two_smul]

end PathPrinting.Slots
