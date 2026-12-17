module

public import PathPrinting.LightData

@[expose] public section
noncomputable section

namespace PathPrinting.Confidence
open MeasureTheory

theorem chargedRow_collect {X : Type} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ]
    (n cost : ℕ) :
    chargedRow μ n cost = Paid.collect n (fun _ => μ.toPMF.map (fun x => (x,cost))) := by
  classical
  induction n with
  | zero =>
    let d : Fin 0 → X := Fin.elim0
    have he : rowPMF (Measure.infinitePi (fun _ : ℕ => μ)) 0 = PMF.pure d := by
      ext x
      have h : x = d := funext fun i => Fin.elim0 i
      subst x
      simp [row_prob]
    rw [chargedRow, he, PMF.pure_map]
    simp [Paid.collect, Paid.ret, d]
  | succ n ih =>
    rw [chargedRow_succ]
    simp only [Paid.collect, ih]

end PathPrinting.Confidence

namespace PathPrinting.Electrical.Dial
open SimpleGraph GraphFlow Flow Slots MeasureTheory Confidence Forest Balls Schedule

local instance contestPoolOption {E : Type} : MeasurableSpace (Option E) := ⊤

theorem row_collect {V : Type} [Fintype V] (C : Dial V) (D : SimpleGraph V)
    (x y : V) (k n cost : ℕ) :
    C.row D x y k n cost =
      Paid.collect n (fun _ =>
        (bandEdges C.P C.c (2^k) C.i D x y).map (fun z => (z,cost))) := by
  classical
  simpa [row, PMF.toMeasure_toPMF] using
    (chargedRow_collect (bandEdges C.P C.c (2^k) C.i D x y).toMeasure n cost)

end PathPrinting.Electrical.Dial
