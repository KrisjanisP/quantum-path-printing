module

public import PathPrinting.ArborMicroVote
public import PathPrinting.ArborStepFocus
public import PathPrinting.ArborPositionStep

@[expose] public section
namespace PathPrinting.Forest.Arbor
open Dialogue Search Hash

variable {V A I S : Type} [Fintype V] {a : ℕ} (b : Setup V) (c : V → ℕ)
  (u : Site V a) (Q : Search (⊤ : SimpleGraph V)) (h : Q = base b c u)
  (D : I → Limit V → Focus V a) (n : ℕ)

def pinStep : (base b c u).LabelSlot I (names V) → ConsoleStep b c a Bool (Option Bool)
  | (_, .inl t) => issueStep b c (.pin u .unchanged u.x (none,none) t)
  | (z, .inr (i,j)) =>
      let d := D z j
      issueStep b c (.pin u d.trim d.pin d.test (i,true))

theorem pinStep_realizes (i : (base b c u).LabelSlot I (names V)) :
    (pinStep b c u D i).Realizes (labelOp b c u D i) := by
  rcases i with ⟨_,_ | ⟨_,_⟩⟩ <;> exact issueStep_realizes b c _

def planStep (p : Stepper (Q.countLabelMenu (names V) n I) A S) :
    ConsoleStep b c a A (ScanToken S n) :=
  Stepper.expand (r := runPanel b c a) (T := BallotToken n) Op.reserve
    (Q.countLabelSlack (names V) n I) p
    (fun i => (pinStep b c u D (h ▸ i)).votes n)

theorem planStep_realizes {p : Stepper ((base b c u).countLabelMenu (names V) n I) A S}
    {t : (base b c u).CountLabel (names V) n I A} (hp : p.Realizes t) :
    (planStep b c u (base b c u) rfl D n p).Realizes (countPlan b c u D t) :=
  hp.expand (q := (base b c u).countLabelMenu (names V) n I) (r := runPanel b c a)
    (T := BallotToken n) (f := fun i => (pinStep b c u D i).votes n)
    (read := fun i => (labelOp b c u D i).votes n) Op.reserve
    ((base b c u).countLabelSlack (names V) n I) (fun i => (pinStep_realizes b c u D i).votes n)

def lookupStep (k : Label V a) :
    ConsoleStep b c a (Option ℕ) (ScanToken (Q.CountLabelScanState (names V)) n) :=
  planStep b c u Q h (stepLookupFocus b c u k) n (Q.countLookupScanStepper _ n)

theorem lookupStep_realizes (k : Label V a) :
    (lookupStep b c u Q h n k).Realizes (countLookup b c u k n) := by
  subst Q
  rw [lookupStep,stepLookupFocus_eq]
  exact planStep_realizes b c u _ n ((base b c u).countLookupScanStepper_realizes _ n)

def tagStep (x y : V) (U B : ℕ) :
    ConsoleStep b c a (Option (Label V a))
      (ScanToken (Q.CountCodeState (names V) (tags V a)) n) :=
  let j := widthExp (names V) (64*U)
  planStep b c u Q h (stepTagFocus b c u x y j) n (Q.countCodeStepper U B n j (tags V a))

theorem tagStep_realizes (x y : V) (U B : ℕ) :
    (tagStep b c u Q h n x y U B).Realizes (countTag b c u x y U B n) := by
  subst Q
  dsimp only [tagStep]
  rw [stepTagFocus_eq]
  exact planStep_realizes b c u _ n ((base b c u).countCodeStepper_realizes U B n _ _)

end PathPrinting.Forest.Arbor
