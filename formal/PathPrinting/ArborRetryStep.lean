module

public import PathPrinting.ArborAttemptStep
public import PathPrinting.ArborPositionStep

@[expose] public section
namespace PathPrinting.Forest.Search
open Dialogue

set_option autoImplicit false

variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G) (n k : ℕ)
  (i : Q.Clock) (f : Fin (rounds V)) (j : Q.Scale) (x y : V)

theorem countRetry_suffix (s fuel : ℕ) (h : s+fuel = k) :
    Q.countRetry n k i f j x y s fuel =
      Dialogue.firstFound (Q.countCheck n k i f j x y) (fun _ z => z) ((List.finRange k).drop s) := by
  induction fuel generalizing s with
  | zero =>
    rw [countRetry,List.drop_eq_nil_of_le (by rw [List.length_finRange]; omega),Dialogue.firstFound]
  | succ fuel ih =>
    have hs : s < k := by omega
    let t : Fin k := ⟨s,hs⟩
    have hd : (List.finRange k).drop s = t :: (List.finRange k).drop (s+1) := by
      rw [List.drop_eq_getElem_cons (by simpa only [List.length_finRange] using hs),
        List.getElem_finRange]
      rfl
    rw [countRetry,dite_eq_left hs,hd,Dialogue.firstFound]
    apply congrArg (Dialogue.bind (Q.countCheck n k i f j x y t))
    funext z
    cases z with
    | none => exact ih (s+1) (by omega)
    | some a => rfl

theorem countRetry_eq_firstFound :
    Q.countRetry n k i f j x y 0 k =
      Dialogue.firstFound (Q.countCheck n k i f j x y) (fun _ z => z) (List.finRange k) := by
  simpa only [List.drop_zero] using Q.countRetry_suffix n k i f j x y 0 k (Nat.zero_add k)

abbrev CountRetryState (G : SimpleGraph V) (n k : ℕ) :=
  Option (Fin k × CountCheckState G n)

abbrev CountRoundBranchState (G : SimpleGraph V) (n k : ℕ) (T : Type) :=
  (T × Option (CountRetryState G n k)) × Option (CountTallyState n)

abbrev CountRoundState (G : SimpleGraph V) (n k : ℕ) (T : Type) :=
  CountTallyState n × Option (CountRoundBranchState G n k T)

variable [DecidableEq V]
local notation "M" => Q.countStepMenu n k

def countRetryStepper (tail head : G.edgeSet → V) :
    Stepper M (Option (V × V)) (CountRetryState G n k) :=
  Stepper.firstFound (Q.countCheckStepper n k i j x y f tail head) (fun _ z => z)

theorem countRetryStepper_realizes (tail head : G.edgeSet → V)
    (ht : tail = (net G).tail) (hh : head = (net G).head) :
    (Q.countRetryStepper n k i f j x y tail head).Realizes (Q.countRetry n k i f j x y 0 k) := by
  rw [countRetryStepper,countRetry_eq_firstFound]
  exact Stepper.Realizes.firstFound (Q.countCheckStepper_realizes n k i j x y f tail head ht hh)
    (fun t => ⟨_,_,Q.countCheckStepper_start_ask n k i j x y f tail head t⟩) _

theorem countRetryStepper_zero_halt (tail head : G.edgeSet → V) :
    let S := Q.countRetryStepper n 0 i f j x y tail head
    S.step S.start = .halt none := rfl

def countMoveStepper (z : Option (V × V)) : Stepper M (MovePair V) (CountTallyState n) :=
  match z with
  | none => Stepper.done none none
  | some (u,v) =>
    (Q.countHitStepper n k i x u f true).map fun l =>
      if l then some (false,x,u)
      else if Q.P s(u,v) then some (true,u,v)
      else some (false,v,y)

theorem countMoveStepper_realizes (z : Option (V × V)) :
    (Q.countMoveStepper n k i f x y z).Realizes (Q.countMove n k i f x y z) := by
  rcases z with _ | ⟨u,v⟩
  · exact Stepper.done_realizes _ _
  · let move (l : Bool) : MovePair V :=
      if l then some (false,x,u) else if Q.P s(u,v) then some (true,u,v) else some (false,v,y)
    have he (l : Bool) : (if l then Dialogue.stop (some (false,x,u))
        else if Q.P s(u,v) then .stop (some (true,u,v)) else .stop (some (false,v,y))) =
        Dialogue.stop (q := (Q.edgeCounts n k).menu) (move l) := by
      cases l <;> cases hP : Q.P s(u,v) <;> simp [move,hP]
    have hd : Q.countMove n k i f x y (some (u,v)) =
        (Q.countHit n k i f true x u).post move := by
      rw [countMove,Dialogue.post]
      exact congrArg (Dialogue.bind (Q.countHit n k i f true x u)) (funext he)
    rw [hd]
    exact (Q.countHitStepper_realizes n k i x u f true).map move

def countRoundStepper {T : Type} (climb : Stepper M Q.Scale T) (tail head : G.edgeSet → V) :
    Stepper M (MovePair V) (CountRoundState G n k T) :=
  (Q.countHitStepper n k i x y f false).bind fun b =>
    if b then
      (climb.bind (fun j => Q.countRetryStepper n k i f j x y tail head)).bind
        (Q.countMoveStepper n k i f x y)
    else Stepper.done ((climb.start,none),none) none

theorem countRoundStepper_realizes {T : Type} (climb : Stepper M Q.Scale T)
    (hc : climb.Realizes (Q.countClimb n k i f x y)) (tail head : G.edgeSet → V)
    (ht : tail = (net G).tail) (hh : head = (net G).head) :
    (Q.countRoundStepper n k i f x y climb tail head).Realizes (Q.countRound n k i f x y) := by
  unfold countRoundStepper countRound
  refine (Q.countHitStepper_realizes n k i x y f false).bind ?_
  intro b
  cases b with
  | false => exact Stepper.done_realizes _ _
  | true =>
    exact (hc.bind fun j => Q.countRetryStepper_realizes n k i f j x y tail head ht hh).bind
      (Q.countMoveStepper_realizes n k i f x y)

end PathPrinting.Forest.Search
