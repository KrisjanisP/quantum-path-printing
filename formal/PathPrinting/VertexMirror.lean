module

public import PathPrinting.BranchMirror
public import PathPrinting.ColumnFormula
public import PathPrinting.SlotMinimum

@[expose] public section
noncomputable section
namespace PathPrinting.Physical
open Slots
open scoped RealInnerProductSpace

variable {V A E D : Type} [Fintype V] [Fintype A] [Fintype E] [Fintype D]
  {p q : ℕ} {L : Slots.Layout V A E D} (e : Wiring L p q)

omit [Fintype V] [Fintype A] [Fintype E] [Fintype D] in
theorem Wiring.column_at (v : V) (j : Loc p q) :
    L.column (fun _ => (2:ℝ)^p) (2^q) v (e.index.symm (v,j)) =
      scale * weight j := by
  classical
  simp only [Slots.Layout.column,WithLp.ofLp_toLp,e.vertex,e.branch,ite_true]
  cases j with
  | inl i =>
    simp [auxiliary,scale,weight,flat,Real.sqrt_mul (show (0:ℝ) ≤ 2 by norm_num)]
    ring
  | inr i =>
    simp [auxiliary,scale,weight,flat,mul_assoc,pow_add,
      Real.sqrt_mul (show (0:ℝ) ≤ 2 by norm_num)]
    ring

def Wiring.localize (x : Space A E D) (v : V) (j : Loc p q) :=
  x (e.index.symm (v,j))

theorem Wiring.column_contraction (v : V) (x : Space A E D) :
    ⟪L.column (fun _ => (2:ℝ)^p) (2^q) v, x⟫ =
      scale * ∑ j, weight j * e.localize x v j := by
  classical
  rw [PiLp.inner_apply,← e.index.symm.sum_comp,Fintype.sum_prod_type,Finset.sum_eq_single v]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.inner_apply,e.column_at,mul_assoc]
    rfl
  · intro w _ hw
    simp [Slots.Layout.column,e.vertex,hw]
  · simp

def byVertex (T : Set V) [DecidablePred (· ∈ T)]
    (x : V → Loc p q → ℝ) (v : V) : Loc p q → ℝ :=
  if v ∈ T then x v else mirror (x v)

/-- Every output coordinate agrees with the reflection. The empty
mask gives the two-terminal walk. A target vertex is left alone. -/
theorem Wiring.vertex_eq (T : Set V) [DecidablePred (· ∈ T)]
    (hv : L.Valid (fun _ => (2:ℝ)^p) (2^q)) {α : ℝ} (ha : α ≠ 0)
    (x : Space A E D) :
    byVertex T (e.localize x) =
      e.localize (x - (2:ℝ) • (L.vertexProjector (2^q) α T).map x) := by
  funext v j
  rw [byVertex]
  change _ = x (e.index.symm (v,j)) -
    2 * (L.vertexProjector (2^q) α T).map x (e.index.symm (v,j))
  rw [L.vertex_coord _ _ _ _ hv (by positivity) (fun _ => by positivity) ha,e.vertex]
  by_cases hm : v ∈ T
  · simp [hm,localize]
  rw [ite_eq_right hm,ite_eq_right hm,mirror_eq,e.column_contraction,e.column_at]
  change e.localize x v j - _ = e.localize x v j - _
  congr 1
  rw [show ∀ z w : ℝ, 2 * (scale * z * (scale * w)) = w * z from by
    intro z w
    linear_combination 2*z*w * scale_sq]

end PathPrinting.Physical
