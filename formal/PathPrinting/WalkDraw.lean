module

public import PathPrinting.StreamScale
public import PathPrinting.QueryMenu
public import PathPrinting.TimedScale
public import PathPrinting.RevealRow
public import PathPrinting.DemandLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph Slots Schedule MeasureTheory
open scoped GraphFlow

def bitsLaw (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :=
  Confidence.rowPMF (Confidence.trials p hp) n

def meanLaw (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :=
  (bitsLaw p hp n).map meanOf

/-- The four measurement requests. Repeated Bernoulli readings expose
only their sample mean. The seed draw is handled separately. -/
inductive WalkDraw (V : Type) [Fintype V] : Pricing where
  | probe (H : SimpleGraph V) (s t : V) (c : V → ℕ) (h J n : ℕ) (j : Index J) :
    WalkDraw V _ (meanLaw (Terminal.sample H s t c h J j)
      ((terminalLayout H s t c h).probeP_mem J 10 h j) n)
      (n*steps (tick j.1.val) 10)
  | test {G : SimpleGraph V} (Q : Search G) (i : Q.Test) (n : ℕ) :
    WalkDraw V _ (meanLaw (Q.mean i) (Q.mean_range i) n) (n*Q.testSteps i)
  | label {G : SimpleGraph V} (Q : Search G) {I : Type} {r : ℕ}
      (T : I → LabelTask V r) (i : Q.LabelSlot I r) (n : ℕ) :
    WalkDraw V _ (meanLaw (Q.labelMean T i) (Q.label_range T i) n) (Q.slotPrice n i.2)
  | edge {G : SimpleGraph V} (Q : Search G) (i : Q.Row) :
    WalkDraw V _ (Q.pmf i) (steps (longClock i.1) 17)

end PathPrinting.Forest
