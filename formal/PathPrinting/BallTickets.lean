module

public import PathPrinting.RowRisk
public import PathPrinting.TallyLaw

@[expose] public section
noncomputable section
namespace PathPrinting
open MeasureTheory Confidence

variable {P : Pricing} {A X : Type} {p : Paid A} {w : ℕ}

/-- Permit a compound observation exactly when individual requests
realize its joint reply and fixed charge. -/
def Bundled (P : Pricing) : Pricing := fun _ μ k => Builds P (ticket μ k)

theorem Builds.expand (h : Builds (Bundled P) p) : Builds P p := by
  obtain ⟨t,rfl⟩ := h
  induction t with
  | stop a => exact ret P a
  | reserve k t ih => exact (pure P () k).seq (fun _ => ih)
  | ask μ k ok t ih => exact (show Builds P (ticket μ k) from ok).seq ih

theorem Builds.mean (ν : Measure Bool) [IsProbabilityMeasure ν]
    (ok : P Bool ν.toPMF w) (n : ℕ) :
    Builds P (ticket ((iidRow ν n).map meanOf) (n*w)) := by
  refine ⟨Recipe.tally ok n Recipe.stop n 0 (by simp),?_⟩
  rw [Recipe.measure_row ν]
  exact Paid.seq_ret _

theorem Builds.row [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (ν : Measure X) [IsProbabilityMeasure ν] (ok : P X ν.toPMF w) (n : ℕ) :
    Builds P (chargedRow ν n w) := by
  classical
  induction n with
  | zero =>
    let d : Fin 0 → X := Fin.elim0
    have he : rowPMF (Measure.infinitePi (fun _ : ℕ => ν)) 0 = PMF.pure d := by
      ext x
      have h : x = d := funext fun i => Fin.elim0 i
      subst x
      simp [row_prob]
    rw [chargedRow,he,PMF.pure_map]
    exact pure P _ _
  | succ n ih =>
    rw [chargedRow_succ]
    exact (ask ok).seq fun _ => ih.send _

end PathPrinting
