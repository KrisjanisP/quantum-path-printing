module

public import PathPrinting.ArborGateWires
public import PathPrinting.ArborGateBlank
public import PathPrinting.ArborAlternate

@[expose] public section
noncomputable section
namespace PathPrinting.Physical.LocalBit

variable {b : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every index in the given list is executed, also in the disabled
sector. A single Hadamard is controlled by one incoming enable wire. -/
def rotor (l : List (Fin b)) (e : Bool) (x : Ripple.Label b → H) : Ripple.Label b → H :=
  fun y => l.foldl (fun w i => if e then Comparison.wireH b i w else w)
    (fun j => x (j,y.2)) y.1

theorem rotor_eq (l : List (Fin b)) (e : Bool) (x : Ripple.Label b → H) :
    rotor l e x = if e then Ripple.rotate l x else x := by
  cases e with
  | true => rfl
  | false =>
    funext y
    change l.foldl (fun w _ => w) (fun j => x (j,y.2)) y.1 = x y
    induction l with
    | nil => rfl
    | cons _ _ ih => exact ih

def conjunction (e j a : Bool) : Bool :=
  blankJoin.act (fun i => if i = 0 then e else j) (single a) ()

theorem conjunction_eq (e j a : Bool) : conjunction e j a = (a ^^ (e && j)) := by
  rw [conjunction,blankJoin,Gate.binary_act,Function.update_self]
  rfl

end PathPrinting.Physical.LocalBit

namespace PathPrinting.Physical.Reader.Pulse
open LocalBit

variable {d r l b : ℕ} (u : Pulse d r l)

/-- Compute the double control once around a turn and uncompute it.
The extra wire is read-only throughout the turn. -/
def paired (e j : Bool) (x : Bool → Field d r l) (a : Bool) : Field d r l :=
  let c := conjunction e j a
  u.2 c (x (conjunction e j c))

theorem paired_eq (e j : Bool) (x : Bool → Field d r l) (a : Bool) :
    u.paired e j x a = u.2 (a ^^ (e && j)) (x a) := by
  simp [paired,conjunction_eq]

def train (b : ℕ) : ℕ → Counts × (Bool → Slice b d r l → Slice b d r l)
  | 0 => (0,fun _ => id)
  | i+1 =>
    let t := train b i
    (t.1 + u.1,fun e x y => u.paired e y.2.2 (fun a => if a then 0 else t.2 e x y) false)

theorem train_eq (b i : ℕ) : u.train b i = u.series b i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [train,series,ih,paired_eq,Bool.false_xor,Bool.false_eq_true,↓reduceIte]

end PathPrinting.Physical.Reader.Pulse
