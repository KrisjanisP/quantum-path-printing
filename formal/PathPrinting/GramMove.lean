module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

namespace PathPrinting.Deferred

/-- Families with the same Gram entries are related by an ambient linear
isometry, even when the vectors are dependent or the index set is infinite. -/
theorem gram_move {X E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (f g : X → E)
    (h : ∀ x y, inner ℂ (f x) (f y) = inner ℂ (g x) (g y)) :
    ∃ U : E →ₗᵢ[ℂ] E, ∀ x, U (f x) = g x := by
  let F : (X →₀ ℂ) →ₗ[ℂ] E := Finsupp.linearCombination ℂ f
  let G : (X →₀ ℂ) →ₗ[ℂ] E := Finsupp.linearCombination ℂ g
  have hGram (a b : X →₀ ℂ) : inner ℂ (F a) (F b) = inner ℂ (G a) (G b) := by
    simp only [F, G, Finsupp.linearCombination_apply, Finsupp.sum_inner,
      Finsupp.inner_sum, inner_smul_left, inner_smul_right, h]
  have hker : F.ker ≤ G.ker := by
    intro a ha
    rw [LinearMap.mem_ker] at ha ⊢
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [← hGram, ha, inner_zero_left]
  obtain ⟨s, hs⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  have hsF (y : F.range) : F (s y) = (y : E) :=
    congrArg (fun z : F.range => (z : E)) (LinearMap.congr_fun hs y)
  let T : F.range →ₗ[ℂ] E := G.comp s
  have hT (y z : F.range) : inner ℂ (T y) (T z) = inner ℂ y z := by
    change inner ℂ (G (s y)) (G (s z)) = inner ℂ (y : E) (z : E)
    rw [← hGram, hsF, hsF]
  have hcompat (a : X →₀ ℂ) : T (F.rangeRestrict a) = G a := by
    have ha : s (F.rangeRestrict a) - a ∈ F.ker := by
      rw [LinearMap.mem_ker, map_sub, hsF]
      exact sub_self _
    have hGa := LinearMap.mem_ker.mp (hker ha)
    rw [map_sub] at hGa
    exact sub_eq_zero.mp hGa
  let L : F.range →ₗᵢ[ℂ] E := T.isometryOfInner hT
  refine ⟨L.extend, fun x => ?_⟩
  let a : X →₀ ℂ := Finsupp.single x 1
  have hFa : F a = f x := by simp [F, a]
  have hGa : G a = g x := by simp [G, a]
  rw [← hFa, ← hGa]
  change L.extend (F.rangeRestrict a : E) = G a
  rw [LinearIsometry.extend_apply]
  exact hcompat a

end PathPrinting.Deferred
