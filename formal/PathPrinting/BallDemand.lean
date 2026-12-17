module

public import PathPrinting.NeighborTail
public import PathPrinting.Recipe

@[expose] public section
noncomputable section
namespace PathPrinting.Builds
open Balls

variable {P : Pricing} {V : Type}

theorem grow {ask : Fresh V} (h : ∀ v S, Builds P (ask v S))
    (v : V) (A k : ℕ) (S : Finset V) : Builds P (Balls.grow ask v A k S) := by
  classical
  induction k generalizing S with
  | zero => exact ret P _
  | succ k ih =>
    rw [Balls.grow]
    split
    · exact ret P _
    · apply (h v S).seq
      intro q
      cases q with
      | none => exact ret P _
      | some u => exact ih _

theorem sweep {ask : Fresh V} (h : ∀ v S, Builds P (ask v S))
    (A : ℕ) (l : List V) (S : Finset V) : Builds P (Balls.sweep ask A l S) := by
  induction l generalizing S with
  | nil => exact ret P _
  | cons v l ih =>
    rw [Balls.sweep]
    apply (grow h v A (A+1) S).seq
    intro q
    cases q with
    | none => exact ret P _
    | some S' => exact ih _

variable [LinearOrder V]

theorem boundedExplore {ask : Fresh V} (h : ∀ v S, Builds P (ask v S))
    (A : ℕ) (fits : V → Prop) (x : V) (R : ℕ) :
    Builds P (Balls.boundedExplore ask A fits x R) := by
  classical
  induction R with
  | zero => exact ret P _
  | succ k ih =>
    rw [Balls.boundedExplore]
    apply ih.seq
    intro q
    cases q with
    | none => exact ret P _
    | some S =>
      dsimp only
      split
      · exact sweep h A _ S
      · exact ret P _

variable {c : V → ℕ} {B : Bank V c} {r : ℕ}

theorem scan (h : ∀ v f, Builds P (locate B r v f))
    (A : ℕ) (fits : V → Prop) (x : V) (R : ℕ) :
    Builds P (Balls.scan B r A fits x R) :=
  boundedExplore (fun v _ => h v _) A fits x R

theorem findTail (h : ∀ v f, Builds P (locate B r v f))
    (A : ℕ) (x : V) (R : ℕ) (y : V) :
    Builds P (Balls.findTail B r A x R y) := by
  classical
  induction R generalizing y with
  | zero => exact ret P _
  | succ k ih =>
    rw [Balls.findTail]
    apply (scan h A (fun _ => True) x k).seq
    intro q
    cases q with
    | none => exact ret P _
    | some S =>
      dsimp only
      split
      · exact ih y
      · apply (h y _).seq
        intro o
        cases o with
        | none => exact ret P _
        | some z => exact (ih z).send _

end PathPrinting.Builds
