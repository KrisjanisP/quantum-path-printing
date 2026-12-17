module

public import Mathlib.Probability.UniformOn
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section
noncomputable section

namespace PathPrinting.SeedWalk

open MeasureTheory
open scoped BigOperators

variable {A B : Type} [Fintype A] [Fintype B]

noncomputable def avg (f : A → ℝ) : ℝ := (∑ a, f a) / (Fintype.card A:ℝ)

theorem avg_equiv (e : A ≃ B) (f : B → ℝ) : avg (fun a => f (e a)) = avg f := by
  simp only [avg, e.sum_comp, Fintype.card_congr e]

theorem avg_prod (f : A × B → ℝ) : avg f = avg (fun a => avg (fun b => f (a,b))) := by
  simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div]
  rw [div_div, mul_comm]

theorem avg_cons {n : ℕ} (f : (Fin (n+1) → A) → ℝ) :
    avg f = avg (fun a => avg (fun w : Fin n → A => f (Fin.cons a w))) := by
  rw [← avg_equiv (Fin.consEquiv (fun _ : Fin (n+1) => A)) f]
  exact avg_prod _

theorem avg_const [Nonempty A] (c : ℝ) : avg (fun _ : A => c) = c := by
  have h : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg, h]

theorem uniform_avg [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    (B : Set A) : (ProbabilityTheory.uniformOn (Set.univ : Set A)).real B =
      avg (fun a => by classical exact if a ∈ B then 1 else 0) := by
  classical
  rw [Measure.real, ProbabilityTheory.uniformOn_univ,
    Measure.count_apply_finite B (Set.toFinite B), ENNReal.toReal_div]
  simp only [ENNReal.toReal_natCast, avg, Finset.sum_boole]
  congr 2
  apply congrArg Finset.card
  ext a
  simp

end PathPrinting.SeedWalk
