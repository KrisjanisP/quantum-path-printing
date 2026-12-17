module

public import PathPrinting.Born

@[expose] public section
noncomputable section
namespace PathPrinting

open MeasureTheory ProbabilityTheory

variable {C I X B : Type} [Fintype C] [Fintype I] [Fintype B]

def padAmplitude (e : C × I ↪ B) (v : C → EuclideanSpace ℝ I) : B → ℝ :=
  Function.extend e (fun y => v y.1 y.2) (fun _ => 0)

def padRead (e : C × I ↪ B) (r : C × I → X) (null : X) : B → X :=
  Function.extend e r (fun _ => null)

def BornOn (v : B → ℝ) (r : B → X) (μ : PMF X) : Prop :=
  (∑ i, (v i)^2) = 1 ∧ ∀ x, μ x = ENNReal.ofReal
    (by classical exact ∑ i, if (r i) = x then (v i)^2 else 0)

omit [Fintype C] [Fintype I] [Fintype B] in
theorem padAmplitude_apply (e : C × I ↪ B) (v : C → EuclideanSpace ℝ I)
    (y : C × I) : padAmplitude e v (e y) = v y.1 y.2 :=
  e.injective.extend_apply _ _ _

omit [Fintype C] [Fintype I] [Fintype B] in
theorem padAmplitude_off (e : C × I ↪ B) (v : C → EuclideanSpace ℝ I)
    (b : B) (hb : ¬∃ x, e x = b) : padAmplitude e v b = 0 :=
  Function.extend_apply' _ _ _ hb

theorem Born.pad {v : C → EuclideanSpace ℝ I} {r : C × I → X}
    {μ : PMF X} (h : Born v r μ) (hv : (∑ j, ‖v j‖^2) = 1)
    (e : C × I ↪ B) (null : X) :
    BornOn (padAmplitude e v) (padRead e r null) μ := by
  classical
  constructor
  · have hs : (∑ y : C × I, (v y.1 y.2)^2) =
        ∑ b : B, (padAmplitude e v b)^2 := by
      apply Fintype.sum_of_injective e e.injective
      · intro b hb
        rw [padAmplitude_off e v b hb]
        simp
      · intro y
        rw [padAmplitude_apply]
    rw [← hs, Fintype.sum_prod_type]
    simpa [EuclideanSpace.real_norm_sq_eq] using hv
  · intro x
    rw [h x]
    congr 1
    apply Fintype.sum_of_injective e e.injective
    · intro b hb
      rw [padAmplitude_off e v b hb]
      simp
    · intro y
      rw [padAmplitude_apply]
      have hr : padRead e r null (e y) = r y :=
        e.injective.extend_apply _ _ _
      rw [hr]

end PathPrinting
