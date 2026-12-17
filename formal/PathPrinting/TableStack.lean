module

public import PathPrinting.BallTable
public import PathPrinting.Recipe

@[expose] public section
noncomputable section
namespace PathPrinting.Balls.Table
open Paid

/-- While computing the left table only the pending boundaries are
stored. The right phase retains one completed sibling. -/
inductive Frame (V : Type)
  | left (n : ℕ) (X Z Y : Finset V)
  | right (X Z Y : Finset V) (l : Grid V)

inductive State (V : Type)
  | enter (n : ℕ) (X Y : Finset V) (fs : List (Frame V))
  | leave (g : Grid V) (fs : List (Frame V))

variable {V : Type} [LinearOrder V]

def merge (X Z Y : Finset V) (l r : Grid V) :=
  if h : Z.Nonempty then tabulate X Y (joinCell Z h l r) else []

def descend (n : ℕ) (X Y : Finset V) (fs : List (Frame V)) : Reply V → State V
  | .inl g => .leave g fs
  | .inr Z =>
    if Z.Nonempty then .enter n X Z (.left n X Z Y :: fs) else .leave [] fs

def step (ask : Node V) : State V → Paid (State V)
  | .enter 0 _ _ fs => ret (.leave [] fs)
  | .enter (n+1) X Y fs => (ask X Y).send (descend n X Y fs)
  | .leave g [] => ret (.leave g [])
  | .leave g (.left n X Z Y :: fs) => ret (.enter n Z Y (.right X Z Y g :: fs))
  | .leave g (.right X Z Y l :: fs) => ret (.leave (merge X Z Y l g) fs)

def output : State V → Option (Grid V)
  | .leave g [] => some g
  | _ => none

/-- Only nonempty splits that push a frame need to pay. -/
def Productive (ask : Node V) : Prop :=
  ∀ X Y Z i, Z.Nonempty → (Sum.inr Z,i) ∈ (ask X Y).support → 0 < i

def rankFrames : List (Frame V) → ℕ
  | [] => 0
  | .left _ _ _ _ :: fs => 3 + rankFrames fs
  | .right _ _ _ _ :: fs => 1 + rankFrames fs

def rank : State V → ℕ
  | .enter _ _ _ fs => 1 + rankFrames fs
  | .leave _ fs => rankFrames fs

end PathPrinting.Balls.Table
