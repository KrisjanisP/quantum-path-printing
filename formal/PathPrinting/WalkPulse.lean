module

public import PathPrinting.WalkDraw
public import PathPrinting.UnitPrice
public import PathPrinting.TallyLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open Schedule ProbabilityTheory MeasureTheory
open scoped GraphFlow

abbrev binary (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) :=
  bernoulliMeasure true false ⟨p,hp⟩

def binaryPMF (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) := (binary p hp).toPMF

/-- Single finite-stage readings, each with a strictly positive price.
No seed, batch, or unrestricted PMF is a primitive here. -/
inductive Pulse (V : Type) [Fintype V] : Pricing where
  | probe (H : SimpleGraph V) (s t : V) (c : V → ℕ) (h J : ℕ) (j : Index J) :
    Pulse V _ (binaryPMF (Terminal.sample H s t c h J j)
      ((terminalLayout H s t c h).probeP_mem J 10 h j))
      (steps (tick j.1.val) 10)
  | test {G : SimpleGraph V} (Q : Search G) (i : Q.Test) :
    Pulse V _ (binaryPMF (Q.mean i) (Q.mean_range i)) (Q.testSteps i)
  | label {G : SimpleGraph V} (Q : Search G) {I : Type} {r : ℕ}
      (T : I → LabelTask V r) (i : Q.LabelSlot I r) :
    Pulse V _ (binaryPMF (Q.labelMean T i) (Q.label_range T i)) (Q.slotPrice 1 i.2)
  | edge {G : SimpleGraph V} (Q : Search G) (i : Q.Row) :
    Pulse V _ (Q.pmf i) (steps (longClock i.1) 17)

theorem Pulse.positive {V X : Type} [Fintype V] {p : PMF X} {w : ℕ} (h : Pulse V X p w) :
    0 < w := by
  cases h with
  | probe => exact steps_pos _ (tick_ge _)
  | test Q i => exact Q.testSteps_pos i
  | label Q T i => exact Q.slotPrice_pos i.2
  | edge => exact steps_pos _ (longClock_ge _)

end PathPrinting.Forest
