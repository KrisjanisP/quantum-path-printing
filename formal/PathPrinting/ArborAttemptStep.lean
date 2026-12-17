module

public import PathPrinting.ArborCascade
public import PathPrinting.ArborCountRetry

@[expose] public section
namespace PathPrinting.Forest.Search
open Dialogue

set_option autoImplicit false

variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G) (n k : ℕ)

/-- Write the finite reply menu directly, without constructing a decoder
or a real-valued oracle. Its address types and prices are unchanged. -/
def countStepMenu : Menu Empty where
  Index := Q.FreshTest k ⊕ Q.FreshRow × Fin k
  Answer := Sum.elim (fun _ => Fin (n+1)) (fun _ => Option G.edgeSet)
  read _ w := w.elim
  price
    | .inl t => n * Q.testSteps t.2
    | .inr (u,_) => Schedule.steps (longClock u.2.1) 17

theorem countStepMenu_eq : Q.countStepMenu n k = (Q.edgeCounts n k).menu := rfl

abbrev CountTallyState (n : ℕ) := Option (Fin (n+1))
abbrev CountSampleState (G : SimpleGraph V) := Option (Option G.edgeSet)
abbrev CountOrientState (n : ℕ) := CountTallyState n × Option (CountTallyState n)
abbrev CountJudgeState (n : ℕ) :=
  CountTallyState n × Option (CountTallyState n × Option (CountTallyState n))
abbrev CountAttemptState (n : ℕ) := CountOrientState n × Option (CountJudgeState n)
abbrev CountCheckState (G : SimpleGraph V) (n : ℕ) :=
  CountSampleState G × Option (CountAttemptState n)

local notation "M" => Q.countStepMenu n k

variable (p : Phase V k) (i : Q.Clock) (j : Q.Scale) (x y : V)

def countSenseStepper (z : Option G.edgeSet) : Stepper M Bool (CountTallyState n) :=
  (Stepper.read M (.inl (p,.inr (i,.inl (z,x,y))))).map
    (fun h => Arbor.senseCounts n h.val)

theorem countSenseStepper_realizes (z : Option G.edgeSet) :
    (Q.countSenseStepper n k p i x y z).Realizes (Q.countSense n k p i x y z) :=
  (Stepper.read_realizes M _).map _

variable [eqV : DecidableEq V]

def countOrientStepper (tail head : G.edgeSet → V) (z : G.edgeSet) :
    Stepper M (Option (V × V)) (CountOrientState n) :=
  (Q.countSenseStepper n k p i x y (some z)).bind fun b =>
    if b then Stepper.done none none else
    let a := tail z
    let c := head z
    if y = a then Stepper.done none (some (c,a)) else
      (Stepper.read M (.inl (p,.inr (i,.inl (some z,x,a))))).map
        (fun h => if Arbor.senseCounts n h.val then some (a,c) else some (c,a))

theorem countOrientStepper_realizes (tail head : G.edgeSet → V)
    (ht : tail = (net G).tail) (hh : head = (net G).head) (z : G.edgeSet) :
    (Q.countOrientStepper n k p i x y tail head z).Realizes (Q.countOrient n k p i x y z) := by
  subst tail
  subst head
  unfold countOrientStepper countOrient
  refine (Q.countSenseStepper_realizes n k p i x y (some z)).bind ?_
  intro b
  cases b
  · by_cases hy : y = (net G).tail z
    · simp only [Bool.false_eq_true,hy,↓reduceIte]
      exact Stepper.done_realizes _ _
    · simp only [Bool.false_eq_true,hy,↓reduceIte]
      exact (Stepper.read_realizes M _).map _
  · exact Stepper.done_realizes _ _

def countLengthStepper : Stepper M (Fin (n+1)) (CountTallyState n) :=
  if x = y then Stepper.done none (Fin.last n) else
    Stepper.read M (.inl (p,.inr (i,.inr (j,true,x,y))))

theorem countLengthStepper_realizes :
    (Q.countLengthStepper n k p i j x y).Realizes (Q.countLength n k p i j x y) := by
  by_cases h : x = y
  · simp only [countLengthStepper,countLength,h,↓reduceIte]
    exact Stepper.done_realizes _ _
  · simp only [countLengthStepper,countLength,h,↓reduceIte]
    exact Stepper.read_realizes M _

def countReuseStepper (reuse : Prop) [dec : Decidable reuse] (total : Fin (n+1)) :
    Stepper M (Fin (n+1)) (CountTallyState n) :=
  if reuse then Stepper.done none total else Q.countLengthStepper n k p i j x y

theorem countReuseStepper_realizes (reuse : Prop) [codeDec : Decidable reuse] (total : Fin (n+1))
    (specDec : Decidable reuse) :
    (Q.countReuseStepper n k p i j x y reuse (dec := codeDec) total).Realizes
      (@ite _ reuse specDec (.stop total) (Q.countLength n k p i j x y)) := by
  by_cases h : reuse
  · simp only [countReuseStepper,h,↓reduceIte]
    exact Stepper.done_realizes _ _
  · simpa only [countReuseStepper,h,↓reduceIte] using Q.countLengthStepper_realizes n k p i j x y

theorem countReuseStepper_halt (reuse : Prop) [Decidable reuse] (h : reuse) (total : Fin (n+1)) :
    let S := Q.countReuseStepper n k p i j x y reuse total
    S.step S.start = .halt total := by
  simp only [countReuseStepper,ite_eq_left h,Stepper.done]

def countJudgeStepper (u v : V) : Stepper M (Option (V × V)) (CountJudgeState n) :=
  (Q.countLengthStepper n k p i j x y).bind fun total =>
    (Q.countReuseStepper n k p i j x u (u = y) total).bind fun left =>
      (Q.countReuseStepper n k p i j v y (v = x) total).map fun right =>
        if Arbor.lengthCompareCounts n left.val total.val &&
          Arbor.lengthCompareCounts n right.val total.val then some (u,v) else none

theorem countJudgeStepper_realizes (u v : V) :
    (Q.countJudgeStepper n k p i j x y u v).Realizes (Q.countJudge n k p i j x y u v) := by
  unfold countJudgeStepper countJudge
  refine (Q.countLengthStepper_realizes n k p i j x y).bind ?_
  intro total
  refine (Q.countReuseStepper_realizes n k p i j x u (u = y) (codeDec := eqV u y) total
    (Classical.propDecidable _)).bind ?_
  intro left
  exact (Q.countReuseStepper_realizes n k p i j v y (v = x) (codeDec := eqV v x) total
    (Classical.propDecidable _)).map _

def countAttemptStepper (tail head : G.edgeSet → V) (z : Option G.edgeSet) :
    Stepper M (Option (V × V)) (CountAttemptState n) :=
  match z with
  | none => Stepper.done ((none,none),none) none
  | some e => (Q.countOrientStepper n k p i x y tail head e).bind fun o =>
      match o with
      | none => Stepper.done (none,none) none
      | some (u,v) => Q.countJudgeStepper n k p i j x y u v

theorem countAttemptStepper_realizes (tail head : G.edgeSet → V)
    (ht : tail = (net G).tail) (hh : head = (net G).head) (z : Option G.edgeSet) :
    (Q.countAttemptStepper n k p i j x y tail head z).Realizes
      (Q.countAttempt n k p i j x y z) := by
  cases z with
  | none => exact Stepper.done_realizes _ _
  | some e =>
    simp only [countAttemptStepper,countAttempt]
    refine (Q.countOrientStepper_realizes n k p i x y tail head ht hh e).bind ?_
    rintro (_ | ⟨u,v⟩)
    · exact Stepper.done_realizes _ _
    · exact Q.countJudgeStepper_realizes n k p i j x y u v

variable (f : Fin (rounds V))

def countSampleStepper (t : Fin k) : Stepper M (Option G.edgeSet) (CountSampleState G) :=
  Stepper.read M (.inr ((f,i,j,x,y),t))

omit eqV in
theorem countSampleStepper_realizes (t : Fin k) :
    (Q.countSampleStepper n k i j x y f t).Realizes
      (request (Q.edgeCounts n k).menu (.inr ((f,i,j,x,y),t))) :=
  Stepper.read_realizes M _

def countCheckStepper (tail head : G.edgeSet → V) (t : Fin k) :
    Stepper M (Option (V × V)) (CountCheckState G n) :=
  (Q.countSampleStepper n k i j x y f t).bind
    (Q.countAttemptStepper n k (some (f,.inr t)) i j x y tail head)

theorem countCheckStepper_realizes (tail head : G.edgeSet → V)
    (ht : tail = (net G).tail) (hh : head = (net G).head) (t : Fin k) :
    (Q.countCheckStepper n k i j x y f tail head t).Realizes (Q.countCheck n k i f j x y t) :=
  (Q.countSampleStepper_realizes n k i j x y f t).bind
    (Q.countAttemptStepper_realizes n k (some (f,.inr t)) i j x y tail head ht hh)

/-- Every attempt starts by asking for its flag sample, even on a diagonal. -/
theorem countCheckStepper_start_ask (tail head : G.edgeSet → V) (t : Fin k) :
    let S := Q.countCheckStepper n k i j x y f tail head t
    S.step S.start = .ask (.inr ((f,i,j,x,y),t)) (fun z => (some z,none)) := rfl

def countHitStepper (b : Bool) : Stepper M Bool (CountTallyState n) :=
  if x = y then Stepper.done none false else
    (Stepper.read M (.inl (some (f,.inl (if b then 1 else 0)),.inr (i,.inl (none,x,y))))).map
      (fun h => !Arbor.senseCounts n h.val)

theorem countHitStepper_realizes (b : Bool) :
    (Q.countHitStepper n k i x y f b).Realizes (Q.countHit n k i f b x y) := by
  by_cases h : x = y
  · simp only [countHitStepper,countHit,h,↓reduceIte]
    exact Stepper.done_realizes _ _
  · simp only [countHitStepper,countHit,h,↓reduceIte]
    exact (Stepper.read_realizes M _).map _

end PathPrinting.Forest.Search
