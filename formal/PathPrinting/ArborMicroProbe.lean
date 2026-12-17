module

public import PathPrinting.ArborMicroVote
public import PathPrinting.ArborTerminalStep

@[expose] public section
namespace PathPrinting.Forest.Arbor
open Dialogue Terminal Schedule

def probeLimit (N : ℕ) := Nat.clog 2 (2048*N*(2*N^2)) / 2

theorem probeLimit_eq (N : ℕ) : probeLimit N = terminalIndex N := rfl

def followSlack (I : Type) (J n : ℕ) (z : I × Index J) (h : Fin (n+1)) :=
  if z.2.2 = false ∧ z.2.1 = Fin.last J ∧ calBitCounts n h.val = false
    then n * steps (Schedule.tick J) 10 else 0

abbrev ScaleToken (N n : ℕ) := ScanToken (CountScaleState N (terminalIndex N) n) n
abbrev RootToken (N n : ℕ) := ScanToken (CountReadState (terminalIndex N) n) n

variable {V : Type} [Fintype V] (b : Setup V) (c : V → ℕ)
local notation "N" => Fintype.card V

def scaleStep (a n : ℕ) : ConsoleStep b c a ℕ (ScaleToken N n) :=
  let J := probeLimit N
  Stepper.expand (q := countStepMenu (Scales N) J n) (r := runPanel b c a) (T := BallotToken n)
    Op.reserve
    (followSlack _ J n) (countScaleScanStep N J n)
    (fun i => (issueStep b c (.scale i.1 i.2 : Op b c a)).votes n)

theorem scaleStep_realizes (a n : ℕ) :
    (scaleStep b c a n).Realizes (countScaleWith b c a n) := by
  let J := terminalIndex N
  exact (countScaleScanStep_realizes N J n).expand
    (q := countStepMenu (Scales N) J n) (r := runPanel b c a) (T := BallotToken n)
    (f := fun i => (issueStep b c (.scale i.1 i.2 : Op b c a)).votes n)
    (read := fun i => (issue (.scale i.1 i.2 : Op b c a)).votes n)
    Op.reserve (countSlack J n _) (fun i =>
      (issueStep_realizes b c (.scale i.1 i.2 : Op b c a)).votes n)

variable {a : ℕ} (T : ℕ) (z : Symbol V a)

def rootStep (n : ℕ) : ConsoleStep b c a Bool (RootToken N n) :=
  let J := probeLimit N
  (Stepper.expand (q := countStepMenu (Fin 1) J n) (r := runPanel b c a) (T := BallotToken n)
    Op.reserve
    (followSlack _ J n) (countRootScanStep J n)
    (fun i => (issueStep b c (.root T z i.2)).votes n)).map (fun v => v 0)

theorem rootStep_realizes (n : ℕ) :
    (rootStep b c T z n).Realizes (countRootWith b c T z n) := by
  let J := terminalIndex N
  exact ((countRootScanStep_realizes J n).expand
    (q := countStepMenu (Fin 1) J n) (r := runPanel b c a) (T := BallotToken n)
    (f := fun i => (issueStep b c (.root T z i.2)).votes n)
    (read := fun i => (issue (.root T z i.2 : Op b c a)).votes n)
    Op.reserve (countSlack J n _) (fun i =>
      (issueStep_realizes b c (.root T z i.2)).votes n)).map (fun v => v 0)

end PathPrinting.Forest.Arbor
