module

public import PathPrinting.Batch
public import PathPrinting.Draws
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
noncomputable section

namespace PathPrinting.Confidence
open MeasureTheory

theorem joint_spec {I A X : Type*} [Fintype I] [Fintype A] [MeasurableSpace X]
    (p q : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (ε δ η : ℝ) (n : ℕ) (hn : 0 < n) (hε : 0 ≤ ε) (hη : 0 < η)
    (hbias : ∀ i, |p i - q i| ≤ δ)
    (hlog : Real.log (2/η) ≤ 2*(n:ℝ)*ε^2)
    (μ : A → Measure X) [∀ a, IsProbabilityMeasure (μ a)]
    (S : A → Set X) (hS : ∀ a, MeasurableSet (S a)) (k : ℕ) {ρ : ℝ}
    (hρ : ∀ a, ρ ≤ (μ a).real (S a))
    (R : (I → ℝ) → (A → ℕ → X) → Prop)
    (hR : ∀ est ω, (∀ i, |est i - q i| ≤ ε+δ) →
      (∀ a, ∃ i < k, ω a i ∈ S a) → R est ω) :
    ((batch p hp).prod (Measure.infinitePi
      (fun a => Measure.infinitePi (fun _ : ℕ => μ a)))).real
      {u | ¬ R (estimate n u.1) u.2} ≤
      Fintype.card I * η + Fintype.card A * (1-ρ)^k := by
  classical
  let ν : Measure (A → ℕ → X) :=
    Measure.infinitePi (fun a => Measure.infinitePi (fun _ : ℕ => μ a))
  let E : Set (I → ℕ → Bool) := {ω | ∃ i, ε+δ ≤ |estimate n ω i - q i|}
  let F : Set (A → ℕ → X) := {ω | ∃ a, ∀ i < k, ω a i ∉ S a}
  have hsub : {u : (I → ℕ → Bool) × (A → ℕ → X) | ¬ R (estimate n u.1) u.2} ⊆
      (E ×ˢ Set.univ) ∪ (Set.univ ×ˢ F) := by
    intro u hu
    by_contra hn
    have hgoodE : ∀ i, |estimate n u.1 i - q i| ≤ ε+δ := by
      intro i
      by_contra hi
      apply hn
      left
      exact ⟨⟨i, le_of_lt (lt_of_not_ge hi)⟩, Set.mem_univ _⟩
    have hgoodF : ∀ a, ∃ i < k, u.2 a i ∈ S a := by
      intro a
      by_contra ha
      apply hn
      right
      refine ⟨Set.mem_univ _, a, ?_⟩
      intro i hi his
      exact ha ⟨i,hi,his⟩
    exact hu (hR (estimate n u.1) u.2 hgoodE hgoodF)
  have hfirst : ((batch p hp).prod ν).real (E ×ˢ Set.univ) = (batch p hp).real E := by
    simp [measureReal_def, Measure.prod_prod]
  have hsecond : ((batch p hp).prod ν).real (Set.univ ×ˢ F) = ν.real F := by
    simp [measureReal_def, Measure.prod_prod]
  change ((batch p hp).prod ν).real _ ≤ _
  calc
    _ ≤ ((batch p hp).prod ν).real ((E ×ˢ Set.univ) ∪ (Set.univ ×ˢ F)) :=
      measureReal_mono hsub
    _ ≤ ((batch p hp).prod ν).real (E ×ˢ Set.univ) +
        ((batch p hp).prod ν).real (Set.univ ×ˢ F) := measureReal_union_le _ _
    _ = (batch p hp).real E + ν.real F := by rw [hfirst, hsecond]
    _ ≤ _ := add_le_add (batch_failure p q hp ε δ η n hn hε hη hbias hlog)
      (miss_table μ S hS k hρ)

end PathPrinting.Confidence
