module

public import PathPrinting.UniformRisk
public import PathPrinting.Uniform
public import Mathlib.Tactic

@[expose] public section
noncomputable section

namespace PathPrinting.SeedWalk

open ProbabilityTheory MeasureTheory
open scoped BigOperators

private theorem uniform_seq_real {A B : Type} [Fintype A] [Nonempty A]
    (f : A → Paid B) (y : B × ℕ) :
    (Paid.seq (uniformCall A) f y).toReal = avg (fun a => (f a y).toReal) := by
  classical
  let _ : MeasurableSpace A := ⊤
  let _ : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  have hu (a : A) : ((uniformOn (Set.univ : Set A)).toPMF a).toReal =
      1 / (Fintype.card A : ℝ) := by
    rw [Measure.toPMF_apply]
    change (uniformOn (Set.univ : Set A)).real {a} = _
    rw [uniform_avg]
    simp [avg]
  have hs : Paid.seq (uniformCall A) f =
      (uniformOn (Set.univ : Set A)).toPMF.bind f := by
    simp only [Paid.seq, uniformCall, PMF.bind_map, Function.comp_def, Nat.zero_add]
    congr 1
    funext a
    convert PMF.map_id (f a) using 1
    ext b
    cases b
    rfl
  rw [hs, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul, hu]
    rw [avg, Finset.sum_div]
    congr 1
    ext a
    ring
  · intro a ha
    exact ENNReal.mul_ne_top ((uniformOn (Set.univ : Set A)).toPMF.apply_ne_top a)
      ((f a).apply_ne_top y)

theorem uniform_split {A B : Type} [Fintype A] [Nonempty A] {k : ℕ}
    (f : (Fin (k+1) → A) → Paid B) :
    Paid.seq (uniformCall (Fin (k+1) → A)) f =
      Paid.seq (uniformCall A) (fun a =>
        Paid.seq (uniformCall (Fin k → A)) (fun w => f (Fin.cons a w))) := by
  classical
  ext y
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [uniform_seq_real, uniform_seq_real, avg_cons]
  congr 1
  ext a
  rw [uniform_seq_real]

theorem uniform_const {A B : Type} [Fintype A] [Nonempty A] (p : Paid B) :
    Paid.seq (uniformCall A) (fun _ => p) = p := by
  classical
  ext y
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [uniform_seq_real, avg_const]

end PathPrinting.SeedWalk
