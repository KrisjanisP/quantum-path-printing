module

public import PathPrinting.PrintCall
public import PathPrinting.ScribeLaw

@[expose] public section
namespace PathPrinting.Electrical.Spool
open SimpleGraph Paid

/-- Top frame first. Keep the deletion in force in both children.
Only a left frame still owes a write. -/
structure Frame (V I : Type) where
  edge : Arrow V I
  target : V
  right : Bool

/-- `none` is failure, and coincident terminals signal successful return.
The only saved data are the active pair and bounded list of frames. -/
structure State (V I : Type) (d : ℕ) where
  active : Option (V × V)
  stack : List (Frame V I)
  fits : stack.length ≤ d

variable {V I : Type} {d : ℕ}

def start (d : ℕ) (x y : V) : State V I d := ⟨some (x,y),[],by simp⟩

def receive (x y : V) (l : List (Frame V I)) (h : l.length < d) :
    Option (Arrow V I) → State V I d
  | none => ⟨none,[],by simp⟩
  | some a => ⟨some (x,a.src),⟨a,y,false⟩::l,h⟩

/-- Skip finished right subtrees without consuming an extra tick.
The first pending write starts its right child, still under the deletion. -/
def unwind : (l : List (Frame V I)) → l.length ≤ d → Tick (Arrow V I) (State V I d)
  | [], _ => .inl true
  | ⟨_,_,true⟩::l, h => unwind l (by simp only [List.length_cons] at h; omega)
  | ⟨a,y,false⟩::l, h => .inr (some a,⟨some (a.dst,y),⟨a,y,true⟩::l,h⟩)

def key (a : Arrow V I) := s(a.src,a.dst)

noncomputable section

def graph (D : SimpleGraph V) : List (Frame V I) → SimpleGraph V
  | [] => D
  | f::l => (graph D l).deleteEdges {key f.edge}

theorem graph_le (D : SimpleGraph V) (l : List (Frame V I)) : graph D l ≤ D := by
  induction l with
  | nil => exact le_rfl
  | cons f l ih => exact ((graph D l).deleteEdges_le _).trans ih

variable [DecidableEq V]

def access (read : Fetch V I) : List (Frame V I) → Fetch V I
  | [] => read
  | f::l => Runner.remove (access read l) (key f.edge)

theorem represents {D : SimpleGraph V} {read : Fetch V I} (h : Represents D read)
    (l : List (Frame V I)) : Represents (graph D l) (access read l) := by
  induction l with
  | nil => exact h
  | cons f l ih => exact ih.delete (key f.edge)

abbrev Menu (V I : Type) (d : ℕ) :=
  Fin d → SimpleGraph V → Fetch V I → V → V → Paid (Option (Arrow V I))

/-- A request returns a silent tick even on failure. The menu index
is the remaining frame allowance for a dry descent at this pair. -/
def step (menu : Menu V I d) (D : SimpleGraph V) (read : Fetch V I) :
    Scribe (Arrow V I) (State V I d) := fun s =>
  match s.active with
  | none => ret (.inl false)
  | some (x,y) =>
    if x = y then ret (unwind s.stack s.fits)
    else if h : s.stack.length < d then
      let j : Fin d := ⟨d-(s.stack.length+1),by omega⟩
      (menu j (graph D s.stack) (access read s.stack) x y).send
        fun z => .inr (none,receive x y s.stack h z)
    else ret (.inl false)

def runner (menu : Menu V I d) (fee : ℕ) : Runner V I (State V I d) where
  writer D read := (step menu D read).surcharge 1
  start _ := start d
  fuel := Script.fuel d
  fee := fee

end
end PathPrinting.Electrical.Spool
