module

public import PathPrinting.Deficits

@[expose] public section

noncomputable section

namespace PathPrinting.GraphFlow

open SimpleGraph
open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-- Cauchy's inequality restricted to the edges of a simple path. -/
theorem path_cauchy {V : Type*} [Fintype V] {G : SimpleGraph V}
    (N : Flow.Net V G.edgeSet) (hN : IsOrientation G N)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) (f : V → ℝ) :
    (f x - f y)^2 ≤ (p.length : ℝ) *
      ∑ e ∈ Finset.univ.filter (fun e : G.edgeSet => e.val ∈ p.edges),
        (Flow.grad N f e)^2 := by
  obtain ⟨t, hunit, hten, hsupp, _⟩ := exists_path_flow G N hN p hp
  let S := Finset.univ.filter (fun e : G.edgeSet => e.val ∈ p.edges)
  have hz : ∀ e, e ∉ S → t e = 0 := by
    intro e he
    apply Classical.not_not.mp
    intro ht
    apply he
    simp [S, (hsupp e).mp ht]
  have hsum : (∑ e ∈ S, t e * Flow.grad N f e) =
      ∑ e, t e * Flow.grad N f e := by
    apply Finset.sum_subset (Finset.subset_univ S)
    intro e _ he
    simp [hz e he]
  have hsquare : (∑ e ∈ S, (t e)^2) = Flow.energy t := by
    unfold Flow.energy
    apply Finset.sum_subset (Finset.subset_univ S)
    intro e _ he
    simp [hz e he]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq S t (Flow.grad N f)
  rw [hsum, hsquare, hunit f, hten] at hc
  exact hc

end PathPrinting.GraphFlow
