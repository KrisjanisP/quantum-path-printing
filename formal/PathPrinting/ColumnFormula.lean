module

public import PathPrinting.VertexProjector

@[expose] public section
noncomputable section

namespace PathPrinting.Slots
open scoped BigOperators RealInnerProductSpace

variable {V A E D : Type} [Fintype V] [Fintype A] [Fintype E] [Fintype D]

theorem Layout.vertex_coord (L : Layout V A E D) (c : V → ℝ) (h α : ℝ)
    (T : Set V) [DecidablePred (· ∈ T)] (hv : L.Valid c h) (hh : 0 < h)
    (hc : ∀ v, 0 < c v) (ha : α ≠ 0) (x : Space A E D) (i : Idx A E D) :
    (L.vertexProjector h α T).map x i =
      if L.owner i ∈ T then 0
      else ⟪L.column c h (L.owner i), x⟫ * L.column c h (L.owner i) i := by
  classical
  let P := L.vertexProjector h α T
  change P.map x i = _
  obtain ⟨f, hf, heq⟩ := (L.vertex_fixed h α T (P.map x)).1 (P.idem x)
  by_cases hm : L.owner i ∈ T
  · simp [hm, ← heq, Layout.lift, hf (L.owner i) hm]
  · have hinner : ⟪L.column c h (L.owner i), x⟫ =
        ⟪L.column c h (L.owner i), P.map x⟫ := by
      calc
        ⟪L.column c h (L.owner i), x⟫ =
            ⟪P.map (L.column c h (L.owner i)), x⟫ := by
          rw [L.vertexProjector_column_fixed c h α T (L.owner i) hh
            (hc (L.owner i)) ha hm]
        _ = ⟪L.column c h (L.owner i), P.map x⟫ := P.symmetric _ _
    have hortho := (orthonormal_iff_ite.mp (L.columns_orthonormal c h hv hh hc))
    have hcoeff : ⟪L.column c h (L.owner i), P.map x⟫ =
        f (L.owner i) * (α * Real.sqrt (h * c (L.owner i) / 2)) := by
      rw [← heq, L.lift_column_sum c h α hh hc]
      simp [inner_sum, inner_smul_right, hortho]
    have hcoord : P.map x i =
        (f (L.owner i) * (α * Real.sqrt (h * c (L.owner i) / 2))) *
          L.column c h (L.owner i) i := by
      rw [← heq, L.lift_column_sum c h α hh hc]
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (L.owner i)]
      · intro v _ hne
        simp [Layout.column, Ne.symm hne]
      · simp
    simp only [hm, ite_false, hinner, hcoeff]
    exact hcoord

end PathPrinting.Slots
