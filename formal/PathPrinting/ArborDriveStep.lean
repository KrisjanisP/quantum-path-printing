module

public import PathPrinting.ArborSegment
public import PathPrinting.ArborCountDrive

@[expose] public section
namespace PathPrinting.Forest.Search

open Dialogue

variable {V S : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G) (n k : ℕ)

theorem countRound_diag (i : Q.Clock) (f : Fin (rounds V)) (x : V) :
    Q.countRound n k i f x x = .stop none := by
  rw [countRound,countHit,ite_eq_left rfl]
  rfl

theorem countRound_starts (i : Q.Clock) (f : Fin (rounds V)) {x y : V} (hxy : x ≠ y) :
    Starts (Q.countRound n k i f x y) := by
  rw [countRound,countHit,ite_eq_right hxy]
  exact True.intro

abbrev CountDriveState (V : Type) [Fintype V] (S : Type) :=
  Option (Fin (rounds V) × V × V × S)

/-- Continue with the first question of the next round in the same step.
An immediate `halt none` on entry needs no question. Other entry halts
are outside the round contract. -/
def countDriveStepper
    (p : Fin (rounds V) → V → V → Stepper (Q.edgeCounts n k).menu (MovePair V) S)
    (x y : V) : Stepper (Q.edgeCounts n k).menu (Option (V × V)) (CountDriveState V S) :=
  ⟨none,fun
    | none => enter p (rounds V) x y
    | some (f,u,v,s) => match (p f u v).step s with
      | .ask j next => .ask j (fun h => some (f,u,v,next h))
      | .halt none => .halt none
      | .halt (some (true,u',v')) => .halt (some (u',v'))
      | .halt (some (false,u',v')) => enter p f.val u' v'⟩
where
  enter (p : Fin (rounds V) → V → V → Stepper (Q.edgeCounts n k).menu (MovePair V) S) :
      ℕ → V → V → Dialogue.Instruction (Q.edgeCounts n k).menu (Option (V × V))
        (CountDriveState V S)
    | 0, _, _ => .halt none
    | l+1, u, v =>
      if hl : l < rounds V then
        let f : Fin (rounds V) := ⟨l,hl⟩
        match (p f u v).step (p f u v).start with
        | .ask j next => .ask j (fun h => some (f,u,v,next h))
        | .halt _ => .halt none
      else .halt none

theorem countDriveStepper_realizes (i : Q.Clock)
    (p : Fin (rounds V) → V → V → Stepper (Q.edgeCounts n k).menu (MovePair V) S)
    (hround : ∀ f x y, (p f x y).Realizes (Q.countRound n k i f x y))
    (hask : ∀ f x y, x ≠ y → ∃ j next, (p f x y).step (p f x y).start = .ask j next)
    (hdiag : ∀ f x, (p f x x).step (p f x x).start = .halt none)
    (x y : V) :
    (Q.countDriveStepper n k p x y).Realizes (Q.countDrive n k i (rounds V) x y) := by
  classical
  let P := Q.countDriveStepper n k p x y
  have remaining (l : ℕ) (hl : l ≤ rounds V) (u v : V) (z : CountDriveState V S)
      (hz : P.step z = countDriveStepper.enter Q n k p l u v) :
      Tracks P.step z (Q.countDrive n k i l u v) := by
    induction l generalizing u v z with
    | zero =>
      rw [countDrive]
      exact .halt hz
    | succ l ih =>
      have hf : l < rounds V := hl
      let f : Fin (rounds V) := ⟨l,hf⟩
      by_cases huv : u = v
      · subst v
        rw [countDrive,dite_eq_left hf,countRound_diag]
        exact .halt (hz.trans (by simp only [countDriveStepper.enter,dite_eq_left hf,hdiag]))
      · rw [countDrive,dite_eq_left hf]
        have ht : Tracks P.step (some (f,u,v,(p f u v).start))
            ((Q.countRound n k i f u v).bind fun
              | none => .stop none
              | some (true,u',v') => .stop (some (u',v'))
              | some (false,u',v') => Q.countDrive n k i l u' v') := by
          refine Tracks.splice (hround f u v) (fun s => some (f,u,v,s)) ?_ ?_
          · intro s j next hs
            simp only [P,countDriveStepper,hs]
          · intro s out hs
            rcases out with _ | ⟨b,u',v'⟩
            · exact .halt (by simp only [P,countDriveStepper,hs])
            · cases b with
              | false =>
                exact ih (Nat.le_of_lt hf) u' v' _ (by simp only [P,countDriveStepper,hs,f])
              | true => exact .halt (by simp only [P,countDriveStepper,hs])
        obtain ⟨j,next,he⟩ := hask f u v huv
        apply ht.same
        rw [hz]
        simp only [P,countDriveStepper,countDriveStepper.enter,dite_eq_left hf,he,f]
  exact remaining (rounds V) le_rfl x y P.start rfl

/-- The two entry conditions can also be recovered from round realization. -/
theorem countDriveStepper_realizes_of_rounds (i : Q.Clock)
    (p : Fin (rounds V) → V → V → Stepper (Q.edgeCounts n k).menu (MovePair V) S)
    (hround : ∀ f x y, (p f x y).Realizes (Q.countRound n k i f x y)) (x y : V) :
    (Q.countDriveStepper n k p x y).Realizes (Q.countDrive n k i (rounds V) x y) := by
  refine Q.countDriveStepper_realizes n k i p hround ?_ ?_ x y
  · intro f u v huv
    have starts {t : Q.CountScan n k (MovePair V)} (ht : (p f u v).Realizes t)
        (hs : Starts t) : ∃ j next, (p f u v).step (p f u v).start = .ask j next := by
      change Tracks _ _ t at ht
      cases ht with
      | halt => exact False.elim hs
      | ask h _ => exact ⟨_,_,h⟩
    exact starts (hround f u v) (Q.countRound_starts n k i f huv)
  · intro f u
    have ht := hround f u u
    rw [Q.countRound_diag n k i f u] at ht
    change Tracks _ _ (.stop none) at ht
    cases ht with
    | halt h => exact h

end PathPrinting.Forest.Search
