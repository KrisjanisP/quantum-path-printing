module

public import PathPrinting.DispatchRun
public import PathPrinting.PulseSteps

@[expose] public section
noncomputable section
namespace PathPrinting

/-- One operation of a stream machine. The only argument of its program
is the register state. A write is committed on a deterministic move. -/
inductive FlatOp (P : Pricing) (V S : Type) : Type 1 where
  | halt (status : Option Bool) (w : ℕ)
  | go (v : Option V) (w : ℕ) (y : S)
  | ask {Y : Type} (p : PMF Y) (w : ℕ) (ok : P Y p w) (next : Y → S)

abbrev Flat (P : Pricing) (V S : Type) := S → FlatOp P V S

namespace Flat
open Scribe
variable {P : Pricing} {V S : Type}

abbrev Output (V : Type) := Paid (Option Bool × List V)

def act (f : S → Output V) : FlatOp P V S → Output V
  | .halt b w => PMF.pure ((b,[]),w)
  | .go v w y => (f y).map (fun z => (keep v z.1,w+z.2))
  | .ask p w _ next => (ticket p w).seq (fun i => f (next i))

def run (r : Flat P V S) : ℕ → S → Output V
  | 0, _ => Paid.ret (none,[])
  | k+1, x => act (run r k) (r x)

/-- In particular, fuel exhaustion is excluded, even when it would
have the same observable result as an intentional abort. -/
def Safe (r : Flat P V S) : ℕ → S → ℕ → Prop
  | 0, _, _ => False
  | k+1, x, m =>
    match r x with
    | .halt _ w => w ≤ m
    | .go _ w y => w ≤ m ∧ Safe r k y (m-w)
    | .ask p w _ next => w ≤ m ∧ ∀ i ∈ p.support, Safe r k (next i) (m-w)

def Move (I : S → Prop) (bank credit : S → ℕ) (x : S) (w : ℕ) (y : S) :=
  I y ∧ w + bank y ≤ bank x ∧ 1 + credit y ≤ credit x + 5*w

def Sound (I : S → Prop) (bank credit : S → ℕ) (x : S) : FlatOp P V S → Prop
  | .halt _ w => w ≤ bank x ∧ 1 ≤ credit x
  | .go _ w y => Move I bank credit x w y
  | .ask p w _ next => w ≤ bank x ∧ ∀ i ∈ p.support, Move I bank credit x w (next i)

def Checked (r : Flat P V S) (I : S → Prop) (bank credit : S → ℕ) :=
  ∀ x, I x → Sound I bank credit x (r x)

def Value (r : Flat P V S) (I : S → Prop) (f : S → Output V) :=
  ∀ x, I x → f x = act f (r x)

inductive Path (r : Flat P V S) : S → Page V → ℕ → Prop where
  | halt {x b w} (h : r x = .halt b w) : Path r x ((b,[]),w) 1
  | go {x y v w z n} (h : r x = .go v w y) (t : Path r y z n) :
      Path r x (keep v z.1,w+z.2) (n+1)
  | ask {Y : Type} {x w z n} (p : PMF Y) (ok : P Y p w)
      (next : Y → S) (i : Y) (h : r x = .ask p w ok next)
      (hi : i ∈ p.support) (t : Path r (next i) z n) :
      Path r x (z.1,w+z.2) (n+1)

end Flat
end PathPrinting
