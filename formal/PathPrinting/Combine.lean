module

public import PathPrinting.Joint

@[expose] public section

namespace PathPrinting.Confidence

open MeasureTheory

theorem combine {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (P : A → Prop) (Q : B → Prop) (R : A → B → Prop) (p q : ℝ)
    (hp : μ.real {x | ¬ P x} ≤ p) (hq : ν.real {y | ¬ Q y} ≤ q)
    (h : ∀ x y, P x → Q y → R x y) :
    (μ.prod ν).real {w | ¬ R w.1 w.2} ≤ p + q := by
  classical
  let E : Set A := {x | ¬ P x}
  let F : Set B := {y | ¬ Q y}
  have hsub : {w : A × B | ¬ R w.1 w.2} ⊆
      (E ×ˢ Set.univ) ∪ (Set.univ ×ˢ F) := by
    intro ⟨x, y⟩ hw
    by_contra hn
    have hx : P x := by
      by_contra hx
      exact hn (Or.inl ⟨hx, Set.mem_univ _⟩)
    have hy : Q y := by
      by_contra hy
      exact hn (Or.inr ⟨Set.mem_univ _, hy⟩)
    exact hw (h x y hx hy)
  have hfirst : (μ.prod ν).real (E ×ˢ Set.univ) = μ.real E := by
    simp [measureReal_def, Measure.prod_prod]
  have hsecond : (μ.prod ν).real (Set.univ ×ˢ F) = ν.real F := by
    simp [measureReal_def, Measure.prod_prod]
  calc
    _ ≤ (μ.prod ν).real ((E ×ˢ Set.univ) ∪ (Set.univ ×ˢ F)) := measureReal_mono hsub
    _ ≤ (μ.prod ν).real (E ×ˢ Set.univ) + (μ.prod ν).real (Set.univ ×ˢ F) :=
      measureReal_union_le _ _
    _ = μ.real E + ν.real F := by rw [hfirst, hsecond]
    _ ≤ p + q := add_le_add hp hq

end PathPrinting.Confidence
