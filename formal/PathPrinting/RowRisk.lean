module

public import PathPrinting.RowProduct
public import PathPrinting.Paid

@[expose] public section
noncomputable section

namespace PathPrinting.Confidence

open MeasureTheory
open scoped BigOperators

variable {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

theorem row_miss (ν : Measure (ℕ → X)) [IsProbabilityMeasure ν] (n : ℕ)
    (P : (Fin n → X) → Prop) :
    miss (rowPMF ν n) P = ν.real {ω | ¬ P (fun i : Fin n => ω i.val)} := by
  unfold miss rowPMF Measure.real
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.to_countable _).measurableSet,
    Measure.toPMF_toMeasure, Measure.map_apply (by fun_prop) (Set.to_countable _).measurableSet]
  rfl

def chargedRow (μ : Measure X) [IsProbabilityMeasure μ] (n cost : ℕ) :
    Paid (Fin n → X) :=
  (rowPMF (Measure.infinitePi (fun _ : ℕ => μ)) n).map (fun d => (d,n*cost))

theorem chargedRow_meets {μ : Measure X} [IsProbabilityMeasure μ]
    {n cost : ℕ} {P : (Fin n → X) → Prop} {δ : ℝ}
    (h : (Measure.infinitePi (fun _ : ℕ => μ)).real
      {ω | ¬ P (fun i : Fin n => ω i.val)} ≤ δ) :
    Paid.Meets (chargedRow μ n cost) P ((n:ℝ)*cost) δ := by
  classical
  unfold Paid.Meets chargedRow miss
  rw [PMF.toOuterMeasure_map_apply]
  change miss (rowPMF (Measure.infinitePi (fun _ : ℕ => μ)) n)
    (fun d => P d ∧ ((n * cost : ℕ) : ℝ) ≤ (n : ℝ) * cost) ≤ δ
  simpa [Nat.cast_mul, row_miss] using h

theorem row_succ (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) :
    rowPMF (Measure.infinitePi (fun _ : ℕ => μ)) (n+1) =
      μ.toPMF.bind (fun x =>
        (rowPMF (Measure.infinitePi (fun _ : ℕ => μ)) n).map (fun d => Fin.cons x d)) := by
  classical
  ext d
  rw [PMF.bind_apply]
  rw [tsum_eq_single (d 0)]
  · rw [PMF.map_apply, tsum_eq_single (Fin.tail d)]
    · simp only [Fin.cons_self_tail, ↓reduceIte]
      rw [row_prob, row_prob, Fin.prod_univ_succ]
      rfl
    · intro a ha
      have h : Fin.cons (d 0) a ≠ d := by
        intro he
        apply ha
        have := congrArg Fin.tail he
        simpa using this
      simp [Ne.symm h]
  · intro b hb
    rw [PMF.map_apply]
    have h : ∀ a : Fin n → X, Fin.cons b a ≠ d := by
      intro a he
      apply hb
      have := congrFun he 0
      simpa using this
    simp [fun a => Ne.symm (h a)]

theorem chargedRow_succ (μ : Measure X) [IsProbabilityMeasure μ] (n cost : ℕ) :
    chargedRow μ (n+1) cost =
      Paid.seq (μ.toPMF.map (fun x => (x,cost)))
        (fun x => Paid.send (chargedRow μ n cost) (fun d => Fin.cons x d)) := by
  rw [chargedRow, row_succ]
  simp [Paid.seq, Paid.send, chargedRow, PMF.map_bind, PMF.bind_map, PMF.map_comp,
    Function.comp_def, Nat.succ_mul, Nat.add_comm]

end PathPrinting.Confidence
