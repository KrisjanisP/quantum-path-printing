module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace PathPrinting.Deferred

/-- A finite family fits in Euclidean space indexed by the same labels,
preserving inner products, norms, and equal vectors. -/
theorem gram_shrink {Z E : Type} [Fintype Z] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (f : Z → E) :
    ∃ g : Z → EuclideanSpace ℂ Z,
      (∀ x y, inner ℂ (g x) (g y) = inner ℂ (f x) (f y)) ∧
      (∀ x, ‖g x‖ = ‖f x‖) ∧ (∀ x y, f x = f y → g x = g y) := by
  let S := Submodule.span ℂ (Set.range f)
  let _ : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range f)
  let fS (x : Z) : S := ⟨f x, Submodule.subset_span (Set.mem_range_self x)⟩
  have hdim : Module.finrank ℂ S ≤ Fintype.card Z := finrank_range_le_card (R := ℂ) f
  let e : Fin (Module.finrank ℂ S) ↪ Z :=
    (Fin.castLEEmb hdim).trans (Fintype.equivFin Z).symm.toEmbedding
  let L : S →ₗᵢ[ℂ] EuclideanSpace ℂ Z :=
    (LinearIsometry.piLpExtendByZero 2 ℂ ℂ e).comp
      (stdOrthonormalBasis ℂ S).repr.toLinearIsometry
  refine ⟨fun x => L (fS x), ?_, ?_, ?_⟩
  · intro x y
    exact L.inner_map_map (fS x) (fS y)
  · intro x
    exact L.norm_map (fS x)
  · intro x y h
    exact congrArg L (Subtype.ext h : fS x = fS y)

end PathPrinting.Deferred
