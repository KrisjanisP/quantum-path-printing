module

public import PathPrinting.RowProduct

@[expose] public section

namespace PathPrinting.Confidence

open MeasureTheory
open scoped BigOperators

noncomputable def iidRow (ν : Measure Bool) [IsProbabilityMeasure ν] (n : ℕ) :=
  rowPMF (Measure.infinitePi (fun _ : ℕ => ν)) n

theorem iidRow_succ (ν : Measure Bool) [IsProbabilityMeasure ν] (n : ℕ) :
    iidRow ν (n+1) =
      ν.toPMF.bind (fun b => (iidRow ν n).map (fun d => Fin.cons b d)) := by
  classical
  ext d
  rw [PMF.bind_apply]
  rw [tsum_eq_single (d 0)]
  · rw [PMF.map_apply, tsum_eq_single (Fin.tail d)]
    · simp only [Fin.cons_self_tail, ↓reduceIte]
      rw [iidRow, row_prob, iidRow, row_prob, Fin.prod_univ_succ]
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
    have h : ∀ a : Fin n → Bool, Fin.cons b a ≠ d := by
      intro a he
      apply hb
      have := congrFun he 0
      simpa using this
    simp [fun a => Ne.symm (h a)]

theorem iidRow_zero (ν : Measure Bool) [IsProbabilityMeasure ν] :
    iidRow ν 0 = PMF.pure (fun _ => false) := by
  classical
  ext d
  have h : d = (fun _ : Fin 0 => false) := funext (fun i => Fin.elim0 i)
  subst d
  simp [iidRow, row_prob]

end PathPrinting.Confidence
