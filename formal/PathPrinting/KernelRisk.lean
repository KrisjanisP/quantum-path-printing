module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section
noncomputable section
namespace PathPrinting.Confidence

open scoped BigOperators

variable {A B : Type}

def miss (p : PMF A) (ok : A → Prop) : ℝ :=
  (p.toOuterMeasure {x | ¬ ok x}).toReal

private theorem outer_le_one (p : PMF A) (s : Set A) : p.toOuterMeasure s ≤ 1 := by
  calc
    p.toOuterMeasure s ≤ p.toOuterMeasure Set.univ := p.toOuterMeasure.mono (Set.subset_univ _)
    _ = 1 := (p.toOuterMeasure_apply_eq_one_iff _).2 (Set.subset_univ _)

theorem miss_nonneg (p : PMF A) (ok : A → Prop) : 0 ≤ miss p ok :=
  ENNReal.toReal_nonneg

theorem miss_le_one (p : PMF A) (ok : A → Prop) : miss p ok ≤ 1 := by
  simpa [miss] using ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤)
    (outer_le_one p {x | ¬ ok x})

theorem miss_pure {x : A} {ok : A → Prop} (hx : ok x) :
    miss (PMF.pure x) ok = 0 := by
  simp [miss, PMF.toOuterMeasure_pure_apply, hx]

theorem miss_mono {p : PMF A} {ok good : A → Prop}
    (h : ∀ a, ok a → good a) : miss p good ≤ miss p ok := by
  apply ENNReal.toReal_mono
  · exact ne_top_of_le_ne_top (by simp) (outer_le_one p _)
  · exact p.toOuterMeasure.mono (fun a ha hok => ha (h a hok))

/-- On a correct first reply, draw a fresh law chosen using that reply.
No guarantee on the continuation is needed after a first error. -/
theorem miss_bind {p : PMF A} {f : A → PMF B} {ok : A → Prop} {good : B → Prop}
    {δ ε : ℝ} (hp : miss p ok ≤ δ) (he : 0 ≤ ε)
    (hf : ∀ a, ok a → miss (f a) good ≤ ε) :
    miss (p.bind f) good ≤ δ + ε := by
  classical
  let bad := {a | ¬ ok a}
  let err := {b | ¬ good b}
  have bound : (p.bind f).toOuterMeasure err ≤
      p.toOuterMeasure bad + ENNReal.ofReal ε := by
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply]
    calc
      _ ≤ ∑' a, (bad.indicator p a + p a * ENNReal.ofReal ε) := by
        apply tsum_le_tsum
        intro a
        dsimp only
        by_cases h : ok a
        · apply le_add_left
          have hfin := ne_top_of_le_ne_top (by simp) (outer_le_one (f a) err)
          exact mul_le_mul_right (by
            rw [← ENNReal.ofReal_toReal hfin]
            exact ENNReal.ofReal_le_ofReal (hf a h)) _
        · rw [Set.indicator_of_mem (show a ∈ bad from h)]
          apply le_add_right
          exact mul_le_of_le_one_right' (outer_le_one (f a) err)
      _ = _ := by rw [tsum_add, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
  have hfin := ne_top_of_le_ne_top (by simp) (outer_le_one p bad)
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩) bound
  rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal he] at h
  exact h.trans (add_le_add_left hp _)

end PathPrinting.Confidence
