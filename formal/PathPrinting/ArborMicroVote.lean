module

public import PathPrinting.ArborCounterStep
public import PathPrinting.ArborToken
public import PathPrinting.ArborSegment

@[expose] public section
namespace PathPrinting.Dialogue
variable {Ω Ψ A : Type} {q : Menu Ω} {r : Menu Ψ}

theorem Starts.post {B : Type} {t : Dialogue q A} (h : Starts t) (f : A → B) :
    Starts (t.post f) := h.bind_left _

theorem Starts.expand {t : Dialogue q A} (h : Starts t) (w : ℕ → r.Index)
    (read : ∀ i, Dialogue r (q.Answer i)) (slack : ∀ i, q.Answer i → ℕ) :
    Starts (t.expand (fun n => .ask (w n) (fun _ => .stop ())) read slack) := by
  cases t with
  | stop => exact False.elim h
  | ask i _ => exact Starts.bind_right (read i) (fun _ => trivial)

theorem starts_settle (t : Dialogue q A) (w : ℕ → r.Index)
    (read : ∀ i, Dialogue r (q.Answer i)) (price : A → ℕ) (u : ℕ) :
    Starts (t.settle (fun n => .ask (w n) (fun _ => .stop ())) read price u) := by
  induction t generalizing u with
  | stop => trivial
  | ask i _ ih => exact Starts.bind_right (read i) (fun x => ih x _)

theorem Starts.votes {t : Dialogue q Bool} (h : Starts t) {n : ℕ} (hn : 0 < n) :
    Starts (t.votes n) := by
  cases n with
  | zero => omega
  | succ n => exact h.bind_left _

end PathPrinting.Dialogue

namespace PathPrinting.Forest.Arbor
open Dialogue
variable {V A S : Type} [Fintype V] {a : ℕ} (b : Setup V) (c : V → ℕ)

def runPanel (b : Setup V) (c : V → ℕ) (a : ℕ) : Menu Empty :=
  ⟨Op b c a,Output,fun _ e => e.elim,Stepper.clip.charge⟩

theorem runPanel_eq (a : ℕ) : runPanel b c a = panel b c a := rfl

abbrev ConsoleStep (b : Setup V) (c : V → ℕ) (a : ℕ) := Stepper (runPanel b c a)

abbrev BallotToken (n : ℕ) := Fin (n+1) × Fin (n+1) × Option Bool
abbrev ScanToken (S : Type) (n : ℕ) := Stepper.Nested S Unit (BallotToken n × Option Bool)

def issueStep (i : Op b c a) : ConsoleStep b c a (Output i) (Option (Output i)) :=
  Stepper.read (runPanel b c a) i

theorem issueStep_realizes (i : Op b c a) : (issueStep b c i).Realizes (issue i) :=
  Stepper.read_realizes (panel b c a) i

end PathPrinting.Forest.Arbor
