module

public import PathPrinting.ChanceProd
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section
noncomputable section
namespace PathPrinting.Confidence

open MeasureTheory
open scoped BigOperators

/-- Fail on the first bad stage. On a good stage draw the continuation
from the law indexed by the reported branch. -/
def after {Ω I : Type} [MeasurableSpace Ω] [Fintype I] (μ : Measure Ω)
    (ok : Ω → Prop) (branch : Ω → I) (r : I → ℝ) : ℝ :=
  μ.real {ω | ¬ ok ω} + ∑ i, μ.real {ω | ok ω ∧ branch ω = i} * r i

theorem after_le {Ω I : Type} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ok : Ω → Prop) (branch : Ω → I)
    (r : I → ℝ) (p q : ℝ) (hp : μ.real {ω | ¬ ok ω} ≤ p)
    (hm : ∀ i, MeasurableSet {ω | ok ω ∧ branch ω = i}) (hq : 0 ≤ q)
    (h : ∀ ω, ok ω → r (branch ω) ≤ q) : after μ ok branch r ≤ p + q := by
  classical
  let f : I → Set Ω := fun i => {ω | ok ω ∧ branch ω = i}
  have hd : Pairwise (fun i j => Disjoint (f i) (f j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    exact hij (hxi.2.symm.trans hxj.2)
  have hs : (∑ i, μ.real (f i)) ≤ 1 := by
    rw [← measureReal_iUnion_fintype hd hm]
    calc
      μ.real (⋃ i, f i) ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := by simp [Measure.real]
  have hb : ∀ i, μ.real (f i) * r i ≤ μ.real (f i) * q := by
    intro i
    by_cases he : (f i).Nonempty
    · obtain ⟨ω, ho, hb⟩ := he
      apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
      simpa [hb] using h ω ho
    · have he' : f i = ∅ := Set.not_nonempty_iff_eq_empty.mp he
      simp [he']
  unfold after
  calc
    μ.real {ω | ¬ok ω} + ∑ i, μ.real (f i) * r i ≤
        p + ∑ i, μ.real (f i) * q := add_le_add hp (Finset.sum_le_sum (fun i _ => hb i))
    _ = p + (∑ i, μ.real (f i)) * q := by rw [Finset.sum_mul]
    _ ≤ p + q := by nlinarith

theorem avg_le {A : Type} [Fintype A] [Nonempty A] (ok : A → Prop) (r : A → ℝ)
    (p q : ℝ) (hp : SeedWalk.chance {a | ¬ ok a} ≤ p) (hq : 0 ≤ q)
    (hr : ∀ a, r a ≤ 1) (h : ∀ a, ok a → r a ≤ q) :
    SeedWalk.avg r ≤ p + q := by
  classical
  let g : A → ℝ := fun a => if ¬ ok a then 1 else 0
  have hb : SeedWalk.avg r ≤ SeedWalk.avg (fun a => g a + q) := by
    unfold SeedWalk.avg
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro a _
    by_cases ha : ok a
    · simpa [g, ha] using h a ha
    · have := hr a
      simp only [g, ha, not_false_eq_true, ↓reduceIte]
      linarith
  have he : SeedWalk.avg (fun a => g a + q) = SeedWalk.chance {a | ¬ ok a} + q := by
    rw [SeedWalk.chance_avg]
    unfold SeedWalk.avg
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [g, Set.mem_ofPred_eq]
    rw [add_div, mul_div_cancel_left₀ _ hc]
    congr 2
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : ok a <;> simp [ha]
  rw [he] at hb
  linarith

end PathPrinting.Confidence
