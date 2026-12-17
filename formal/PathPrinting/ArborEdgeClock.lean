module

public import PathPrinting.ArborAttemptStep

@[expose] public section
namespace PathPrinting.Forest.Search

open Dialogue Arbor Schedule

variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G) (n k : ℕ)

abbrev CountClockState := Fin (Q.K+2) × Bool

/-- A passing reply keeps the clock index; the last index is exhaustion. -/
def countClockStepper :
    Stepper (Q.edgeCounts n k).menu (Option Q.Clock) Q.CountClockState :=
  let q := Q.countStepMenu n k
  ⟨(0,false),fun (j,passed) =>
    if hj : j.val ≤ Q.K then
      let i : Q.Clock := ⟨j.val,Nat.lt_succ_of_le hj⟩
      if passed then .halt (some i) else
        .ask (q := q) (.inl (none,.inl (i,false))) fun h =>
          if calBitCounts n h.val then (j,true)
          else (⟨j.val+1,by omega⟩,false)
    else .halt none⟩

private theorem countClock_tracks (j : Fin (Q.K+2)) (fuel : ℕ)
    (he : j.val+fuel = Q.K+1) :
    Tracks (Q.countClockStepper n k).step (j,false) (Q.countClock n k j.val fuel) := by
  induction fuel generalizing j with
  | zero =>
    have hj : ¬ j.val ≤ Q.K := by omega
    rw [countClock]
    exact .halt (by simp [countClockStepper,hj])
  | succ fuel ih =>
    have hj : j.val ≤ Q.K := by omega
    let j' : Fin (Q.K+2) := ⟨j.val+1,by omega⟩
    rw [countClock,dite_eq_left hj]
    refine .ask (next := fun h => if calBitCounts n h.val then (j,true) else (j',false))
      (by
        simp [countClockStepper,hj,j']
        rfl) ?_
    intro h
    by_cases hp : calBitCounts n h.val
    · simp only [ite_eq_left hp]
      exact .halt (by simp [countClockStepper,hj])
    · simp only [ite_eq_right hp]
      exact ih j' (by dsimp [j']; omega)

theorem countClockStepper_realizes :
    (Q.countClockStepper n k).Realizes (Q.countClock n k 0 (Q.K+1)) :=
  countClock_tracks Q n k 0 (Q.K+1) (by simp)

abbrev CountClimbState := Fin (Q.b+3) × Bool

variable [DecidableEq V] (i : Q.Clock) (f : Fin (rounds V)) (x y : V)

/-- A diagonal needs no query. Off the diagonal, a passing reply keeps
the scale index and exhaustion returns the last scale. -/
def countClimbStepper : Stepper (Q.edgeCounts n k).menu Q.Scale Q.CountClimbState :=
  let q := Q.countStepMenu n k
  ⟨(0,false),fun (s,passed) =>
    if hs : s.val ≤ Q.b+1 then
      let j : Q.Scale := ⟨s.val,Nat.lt_succ_of_le hs⟩
      if x = y then .halt j else
        if passed then .halt j else
          .ask (q := q) (.inl (some (f,.inl 2),.inr (i,.inr (j,false,x,y)))) fun h =>
            if halfBitCounts n h.val then (s,true)
            else (⟨s.val+1,by omega⟩,false)
    else .halt (Fin.last (Q.b+1))⟩

private theorem countClimb_tracks (s : Fin (Q.b+3)) (fuel : ℕ)
    (he : s.val+fuel = Q.b+2) :
    Tracks (Q.countClimbStepper n k i f x y).step (s,false)
      (countClimb.go Q n k i f x y s.val fuel) := by
  induction fuel generalizing s with
  | zero =>
    have hs : ¬ s.val ≤ Q.b+1 := by omega
    rw [countClimb.go]
    exact .halt (by simp [countClimbStepper,hs])
  | succ fuel ih =>
    have hs : s.val ≤ Q.b+1 := by omega
    rw [countClimb.go,dite_eq_left hs]
    by_cases hxy : x = y
    · rw [ite_eq_left hxy]
      exact .halt (by simp [countClimbStepper,hs,hxy])
    · rw [ite_eq_right hxy]
      let s' : Fin (Q.b+3) := ⟨s.val+1,by omega⟩
      refine .ask (next := fun h => if halfBitCounts n h.val then (s,true) else (s',false))
        (by
          simp [countClimbStepper,hs,hxy,s']
          rfl) ?_
      intro h
      by_cases hp : halfBitCounts n h.val
      · simp only [ite_eq_left hp]
        exact .halt (by simp [countClimbStepper,hs,hxy])
      · simp only [ite_eq_right hp]
        exact ih s' (by dsimp [s']; omega)

theorem countClimbStepper_realizes :
    (Q.countClimbStepper n k i f x y).Realizes (Q.countClimb n k i f x y) :=
  countClimb_tracks Q n k i f x y 0 (Q.b+2) (by simp)

end PathPrinting.Forest.Search
