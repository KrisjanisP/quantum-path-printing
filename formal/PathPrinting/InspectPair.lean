module

public import PathPrinting.InspectOrder
public import PathPrinting.InspectResult

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection
open Kruskal Electrical SimpleGraph Balls Paid

/-- No label may be inferred from exhausting the order search. -/
inductive Answer (V X : Type)
  | abort
  | far
  | remove (edge : Sym2 V)
  | save (dist : ℕ) (seed : X)

def record {V X : Type} (z : X) : Reply V → Answer V X
  | .inl e => .remove e
  | .inr i => .save i z

namespace Sheet
variable {c : Sheet} {n : ℕ}

def cost (c : Sheet) (n : ℕ) (T A : ℝ) := T+(c.h*((c.tape n:ℝ)+T)+A)

def error (c : Sheet) (n : ℕ) (P : Settings) :=
  P.η + (c.h*(c.α n+P.η)+(c.α n+c.loss+P.η)^c.h+c.risk P n)

namespace Station
variable (s : c.Station n) (C : Dial (Fin n)) (D : SimpleGraph (Fin n)) (a b : Fin n)

def attempt : Paid (Option (c.Seed n)) :=
  (Thin.draw c.l (width n c.h)).seq fun z =>
    (ask C.P C.c c.L C.i ((s.order z).graph D) a b).send (fun yes => if yes then some z else none)

def accepted (z : c.Seed n) := s.RegularOrder D z ∧ ((s.order z).graph D).Reachable a b

variable [NeZero n]

def scan (z : c.Seed n) := (s.machine C D z).scan c.l a b

def print (z : c.Seed n) := (s.machine C D z).print c.l a b

def inspect : Paid (Answer (Fin n) (c.Seed n)) :=
  (ask C.P C.c c.H C.i D a b).seq fun yes =>
    if yes then (retryNone (s.attempt C D a b) c.h).seq fun
      | none => ret .abort
      | some z => (s.scan C D a b z).send (record z)
    else ret .far

def Valid (G : SimpleGraph (Fin n)) (S : Set (Fin n)) (es : List (Sym2 (Fin n))) (A : ℝ) :
    Answer (Fin n) (c.Seed n) → Prop
  | .abort => False
  | .far => ¬ Near D a b c.H
  | .remove e => Restart G S es c.w a c.L e
  | .save i z => Saved D a b i (s.machine C D z) c.l A (c.risk C.P n)

/-- Cost certificate required only for routes that could be selected
on the simultaneous wire event. It can depend on the sampled route. -/
def Budget (A : ℝ) : Prop :=
  0 ≤ A ∧ ∀ z, s.RegularOrder D z →
    ∀ p : (tree ((s.order z).graph D) (s.order z).key).Walk a b,
      (s.chart z).Bands c.l p → p.length ≤ c.L →
      (s.chart z).Bill C.P C.c D ((s.order z).graph D) c.l p A

end Station

structure Setup (c : Sheet) (C : Dial (Fin n)) (G D : SimpleGraph (Fin n))
    (x y a b : Fin n) (M : ℕ) (T : ℝ) : Prop where
  fits : c.Fits n
  clock : Tuned G x y C.c M C.P C.i T
  rank : Bounded (core G x y) c.w
  distinct : a ≠ b
  sub : D ≤ G
  room : c.L ≤ M
  left : ClockReuse.Ball G x a M
  right : ClockReuse.Ball G x b M
  fine : 5*C.P.θ < 1/24

end Sheet
end PathPrinting.Blocks.Inspection
