module

public import PathPrinting.ArborEdgeClock
public import PathPrinting.ArborDriveStep
public import PathPrinting.ArborRetryStep
public import PathPrinting.ArborNumbering

@[expose] public section
namespace PathPrinting.Forest.Search
open Dialogue

variable {N : ℕ} {G : SimpleGraph (Fin N)} (Q : Search G) (n k : ℕ)
  (i : Q.Clock) (x y : Fin N)

abbrev RoundToken := CountRoundState G n k Q.CountClimbState

/-- Every attempt uses the same canonical ordering of the measured
endpoints. A drive stores only one round, regardless of split depth. -/
def splitStepper :
    Stepper (Q.countStepMenu n k) (Option (Fin N × Fin N))
      (CountDriveState (Fin N) (Q.RoundToken n k)) :=
  Q.countDriveStepper n k (fun f v w =>
    Q.countRoundStepper n k i f v w (Q.countClimbStepper n k i f v w)
      (numberedNet G).tail (numberedNet G).head) x y

theorem splitStepper_realizes :
    (Q.splitStepper n k i x y).Realizes (Q.countDrive n k i (rounds (Fin N)) x y) := by
  unfold splitStepper
  refine Q.countDriveStepper_realizes_of_rounds n k i _ ?_ x y
  intro f v w
  exact Q.countRoundStepper_realizes n k i f v w _ (Q.countClimbStepper_realizes n k i f v w)
    _ _ (by rw [numberedNet_eq]) (by rw [numberedNet_eq])

def firstStepper :
    Stepper (Q.countStepMenu n k) Q.ScanResult
      (Q.CountClockState × Option (CountDriveState (Fin N) (Q.RoundToken n k))) :=
  (Q.countClockStepper n k).bind (q := Q.countStepMenu n k) fun
    | none => Stepper.done none none
    | some j => (Q.splitStepper n k j x y).map (fun z => some (j,z))

theorem firstStepper_realizes :
    (Q.firstStepper n k x y).Realizes (Q.countFirst n k x y) := by
  rw [firstStepper,countFirst]
  refine (Q.countClockStepper_realizes n k).bind ?_
  rintro (_|j)
  · exact Stepper.done_realizes _ _
  · exact (Q.splitStepper_realizes n k j x y).map _

end PathPrinting.Forest.Search
