module

public import PathPrinting.OuterFilms
public import PathPrinting.WriteDeadline

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open Kruskal Electrical SimpleGraph Locality Balls Paid Portal

/-- Pending commands contain only pins, depth and scale. -/
inductive Frame (V E : Type)
  | call (k : ℕ) (x y : V)
  | submit (e : E) (x y a b : V)

inductive Work (V E : Type) (M : E → Type)
  | start (k : ℕ) (x y : V)
  | loop (stack : List (Frame V E))
  | run (stack : List (Frame V E)) (e : E) (x y a b : V) (m : ℕ) (z : M e)

namespace Engine
variable {V E : Type} {M : E → Type}

def dispatch (k : ℕ) (x y : V) (stack : List (Frame V E)) :
    Option (E × V × V) → Tick V (Work V E M)
  | none => .inl false
  | some (e,a,b) => .inr (none,.loop (.call k x a :: .submit e x y a b :: .call k b y :: stack))

variable [DecidableEq V] (c : Engine V E M)

def step : Scribe V (Work V E M)
  | .start k x y => ret (.inr (some x,.loop [.call k x y]))
  | .loop [] => ret (.inl true)
  | .loop (.call 0 x y :: stack) =>
    if x = y then ret (.inr (none,.loop stack)) else ret (.inl false)
  | .loop (.call (k+1) x y :: stack) =>
    if x = y then ret (.inr (none,.loop stack)) else (c.cut x y).send (dispatch k x y stack)
  | .loop (.submit e x y a b :: stack) =>
    ret (.inr (none,.run stack e x y a b (c.limit e) (c.beginAt e)))
  | .run _ _ _ _ _ _ 0 _ => ret (.inl false)
  | .run stack e x y a b (m+1) z =>
    (c.ink e x y a b z).send (Scribe.enter (Work.run stack e x y a b m) (.loop stack))

/-- Crude all-branch bound on ticks; this is not the successful invoice. -/
def duration (T : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => 1+(duration T k+((T+2)+duration T k))

def execute (T k : ℕ) (x y : V) := c.step.run (duration T k+2) (.start k x y)

def timed (T k : ℕ) (x y : V) (cap : ℕ) := c.step.limited (duration T k+2) (.start k x y) cap

end Engine
end PathPrinting.Blocks.Outer
