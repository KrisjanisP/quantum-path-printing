module

public import PathPrinting.Batch

@[expose] public section

namespace PathPrinting.Confidence

open MeasureTheory
open scoped BigOperators

/-- Every predicate on the estimates defines a measurable event. -/
theorem estimate_event {I : Type} [Fintype I] (n : ℕ) (P : (I → ℝ) → Prop) :
    MeasurableSet {ω : I → ℕ → Bool | P (estimate n ω)} := by
  classical
  let data : (I → ℕ → Bool) → (I → Fin n → Bool) :=
    fun ω i k => ω i k
  have hdata : Measurable data := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro k
    exact (measurable_pi_apply k.val).comp (measurable_pi_apply i)
  have heq : ∀ ω ω', data ω = data ω' → estimate n ω = estimate n ω' := by
    intro ω ω' h
    funext i
    unfold estimate sampleMean
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k < n := Finset.mem_range.mp hk
    have := congrFun (congrFun h i) ⟨k, hk'⟩
    exact congrArg (fun b => if b then (1 : ℝ) else 0) this
  let S : Set (I → Fin n → Bool) := {d | ∃ ω, data ω = d ∧ P (estimate n ω)}
  have hS : MeasurableSet S := (Set.toFinite S).measurableSet
  have : {ω : I → ℕ → Bool | P (estimate n ω)} = data ⁻¹' S := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, S]
    constructor
    · intro h
      exact ⟨ω, rfl, h⟩
    · rintro ⟨ω', h, hp⟩
      rw [← heq ω' ω h]
      exact hp
  rw [this]
  exact hdata hS

end PathPrinting.Confidence
