module

public import PathPrinting.ShotBounds
public import PathPrinting.SharedCredit
public import PathPrinting.PortSource

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Paid SimpleGraph Schedule

variable {V I : Type} [Fintype V] {G : SimpleGraph V}

/-- Ordinary shots, slot-bearing samples, or deterministic verifier
lookups. Only a slot-bearing sample supplies a retained occurrence. -/
inductive Mounted (S : Socket G I) (c : V → ℕ) [Fintype I] : Pricing where
  | ordinary {X μ w} (h : Shot G c X μ w) : Mounted S c X μ w
  | sample (D : SimpleGraph V) (hd : D ≤ G) (C : Dial V) (hc : C.c = c)
      (x y : V) (hne : x ≠ y) (q : ℕ) :
    Mounted S c (Option (Stamped D I)) (S.feed D C x y (2^q)) (steps (tick C.i) C.P.bits)
  | verify (x : V) (i : I) : Mounted S c (Option V) (PMF.pure ((S.ask x i).map Prod.fst)) 1

variable [Fintype I] (S : Socket G I)

/-- The draw site supplies the exact cut list for a slot-bearing request.
The numerical recipe selector cannot change this operation. -/
inductive SlotOp (S : Socket G I) (c : V → ℕ) (b : Bounds) :
    (X : Type) → PMF X → ℕ → Type where
  | sample (D : SimpleGraph V) (C : Dial V) (hc : C.c = c)
      (x y : V) (hne : x ≠ y) (q : ℕ) (token : Permit b G D C.P q) :
    SlotOp S c b (Option (Stamped D I)) (S.feed D C x y (2^q)) (steps (tick C.i) C.P.bits)
  | verify (x : V) (i : I) : SlotOp S c b (Option V) (PMF.pure ((S.ask x i).map Prod.fst)) 1

abbrev Request (c : V → ℕ) (b : Bounds) (X : Type) (μ : PMF X) (w : ℕ) :=
  Rated G c b X μ w ⊕ SlotOp S c b X μ w

abbrev stock (c : V → ℕ) (b : Bounds) : Inventory where
  price := Mounted S c
  Item := Request S c b
  ok := by
    intro X μ w op
    rcases op with v | (⟨D,C,hc,x,y,hne,q,t⟩|⟨x,i⟩)
    · exact .ordinary v.1.valid
    · exact .sample D t.cuts.le C hc x y hne q
    · exact .verify x i

def numerical {c : V → ℕ} {b : Bounds} {X μ w} (h : Fare G c b X μ w) :
    (stock S c b).Item X μ w :=
  Sum.inl (Classical.choice h)

end PathPrinting.Electrical
