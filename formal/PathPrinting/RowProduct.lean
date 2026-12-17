module

public import PathPrinting.FiniteTrial
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

namespace PathPrinting.Confidence

open MeasureTheory
open scoped BigOperators

variable {I X : Type} [Fintype I] [Fintype X] [MeasurableSpace X]
  [MeasurableSingletonClass X]

noncomputable def rowPMF (ν : Measure (ℕ → X)) [IsProbabilityMeasure ν]
    (n : ℕ) : PMF (Fin n → X) :=
  (ν.map (fun x (j : Fin n) => x j.val)).toPMF

theorem rows_prob (ν : I → Measure (ℕ → X)) [∀ i, IsProbabilityMeasure (ν i)]
    (n : ℕ) (d : I → Fin n → X) :
    ((Measure.infinitePi ν).map (takeSlots n)).toPMF d =
      ∏ i, rowPMF (ν i) n (d i) := by
  classical
  rw [Measure.toPMF_apply]
  change ((Measure.infinitePi ν).map
    (fun x i j => x i j.val)) {d} = _
  rw [Measure.infinitePi_map_pi (f := fun _ x (j : Fin n) => x j.val)
      ν (fun _ => by fun_prop),
    Measure.infinitePi_singleton_of_fintype]
  rfl

theorem row_prob (ν : Measure X) [IsProbabilityMeasure ν] (n : ℕ)
    (d : Fin n → X) :
    rowPMF (Measure.infinitePi (fun _ : ℕ => ν)) n d = ∏ j, ν.toPMF (d j) := by
  classical
  rw [rowPMF, Measure.toPMF_apply,
    Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
    Measure.infinitePi_singleton_of_fintype]
  rfl

end PathPrinting.Confidence
