module

public import PathPrinting.SingleUse
public import PathPrinting.QueryMenu

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open Dialogue Schedule
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G) (n k : ℕ)

abbrev Scan (A : Type) := Dialogue (Q.edgeMenu n k) A
abbrev Address := (Q.edgeMenu n k).Index

/-- Every attempt owns a separate phase, including its flagged draw. -/
def phaseOf : Q.Address n k → Phase V k
  | .inl (p,_) => p
  | .inr ((f,_),t) => some (f,.inr t)

def area (p : Phase V k) (a : Q.Address n k) := Q.phaseOf n k a = p

def sense (p : Phase V k) (i : Q.Clock) (z : Option G.edgeSet) (x y : V) :
    Q.Scan n k Bool :=
  .get (Q.edgeMenu n k) (.inl (p,.inr (i,.inl (z,x,y)))) (fun r : ℝ => decide (1/8 < r))

def queryHit (i : Q.Clock) (f : Fin (rounds V)) (b : Bool) (x y : V) :
    Q.Scan n k Bool :=
  if x = y then .stop false else
    .get (Q.edgeMenu n k) (.inl (some (f,.inl (if b then 1 else 0)),.inr (i,.inl (none,x,y))))
      (fun r : ℝ => !decide (1/8 < r))

theorem hit_block (i : Q.Clock) (f : Fin (rounds V)) (b : Bool) (x y : V) :
    (Q.queryHit n k i f b x y).Block (Q.area n k (some (f,.inl (if b then 1 else 0))))
      (n*Q.rate i) := by
  rw [queryHit]
  split
  · exact .stop _ _ _
  · exact .get rfl (Nat.mul_le_mul_left n (le_max_left _ _))

theorem hit_eval (i : Q.Clock) (f : Fin (rounds V)) (b : Bool) (x y : V)
    (w : Q.Observations k × Q.Samples) :
    (Q.queryHit n k i f b x y).eval w = Q.ask w.1 i f.val b x y := by
  by_cases h : x = y <;> simp only [queryHit,ask,h,↓reduceIte,dite_eq_left f.isLt,Fin.eta] <;> rfl

def lengthValue (j : Q.Scale) (r : ℝ) :=
  4*(2:ℝ)^j.val * (1 / min 1 (max (1/2) r) - 1)

def lengthRead (p : Phase V k) (i : Q.Clock) (j : Q.Scale) (x y : V) : Q.Scan n k ℝ :=
  if x = y then .stop (Q.lengthValue j 1) else
    .get (Q.edgeMenu n k) (.inl (p,.inr (i,.inr (j,true,x,y)))) (Q.lengthValue j)

theorem length_eval (p : Phase V k) (i : Q.Clock) (j : Q.Scale) (x y : V)
    (w : Q.Observations k × Q.Samples) :
    (Q.lengthRead n k p i j x y).eval w = Q.lengthAt (Q.slice w.1 p) i j x y := by
  by_cases h : x = y <;> simp only [lengthRead,lengthAt,signal,h,↓reduceIte] <;> rfl

theorem length_block (p : Phase V k) (i : Q.Clock) (j : Q.Scale) (x y : V) :
    (Q.lengthRead n k p i j x y).Block
      (fun a => a = .inl (p,.inr (i,.inr (j,true,x,y)))) (n*Q.rate i) := by
  rw [lengthRead]
  split
  · exact .stop _ _ _
  · exact .get rfl (Nat.mul_le_mul_left n (le_max_right _ _))

end PathPrinting.Forest.Search
