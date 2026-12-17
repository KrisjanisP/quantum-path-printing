module

public import PathPrinting.FreshClock
public import PathPrinting.AnswerTape

@[expose] public section
noncomputable section
namespace PathPrinting.Hidden
open Physical
variable {I A C V : Type} {w : ℕ}

/-- One classical query into a possibly nonblank target, followed by
a transition determined by the resulting word. -/
def Move.xor (i : I) (code : A → Word w) (b : Word w) (k : Word w → Option C) : Move I A C V :=
  .ask i (fun a => xorWord b (code a)) k

theorem Clerk.run_xor (p : Clerk I A C V) (i : I) (code : A → Word w) (b : Word w)
    (k : Word w → Option C) {c : C} (h : p.command c = .xor i code b k)
    (j T : ℕ) (o : I → A) (u : List V) :
    p.run (j+1) (T+1) o (some c) u = p.run j T o (k (xorWord b (code (o i)))) u := by
  rw [Clerk.run,h]
  rfl

end PathPrinting.Hidden
