module

public import PathPrinting.BallRun
public import PathPrinting.RequestDeadline

@[expose] public section
noncomputable section
namespace PathPrinting.Builds
open Balls

theorem grid {V : Type} [LinearOrder V] {P : Pricing} {ask : Node V}
    (h : ∀ X Y, Builds P (ask X Y)) (m : ℕ) (X Y : Finset V) :
    Builds P (Balls.build ask m X Y) := by
  induction m generalizing X Y with
  | zero => exact ret P _
  | succ m ih =>
    rw [Balls.build]
    apply (h X Y).seq
    intro a
    cases a with
    | inl g => simpa only using ret P g
    | inr Z =>
      dsimp only
      split
      · exact (ih X Z).seq (fun _ => (ih Z Y).send _)
      · exact ret P _

theorem streamStep {V : Type} [LinearOrder V] {P : Pricing} {ask : Node V}
    (h : ∀ X Y, Builds P (ask X Y)) (m : ℕ) (z : Stream.Stack V) :
    Builds P (Stream.step ask m z) := by
  cases z with
  | nil => exact ret P _
  | cons cmd rest =>
    cases cmd with
    | write v => exact ret P _
    | call n x y =>
      cases n with
      | zero => exact ret P _
      | succ n =>
        rw [Stream.step]
        exact (grid h m {x} {y}).send _

theorem streamTimed {V : Type} [LinearOrder V] {P : Pricing} {ask : Node V}
    (h : ∀ X Y, Builds P (ask X Y)) (m : ℕ) :
    ∃ t : Scribe.Timed P V (Stream.Stack V), (∀ x n, (t x n).Within n) ∧
      (∀ x n, (t x n).law = (Stream.step ask m x).timeout n) ∧
      ∀ k x n, Scribe.execute t k x n = (Stream.step ask m).limited k x n :=
  Scribe.compile (streamStep h m)

end PathPrinting.Builds
