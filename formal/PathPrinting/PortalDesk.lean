module

public import PathPrinting.PortalPass
public import PathPrinting.PortalEmit

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open Kruskal Electrical SimpleGraph Balls Paid Inspection

/-- Once a pass completes only the selected arcs, the filter, and
one active replay stack are retained. The append tape is write-only. -/
inductive Desk (V X : Type)
  | boot (a b : V)
  | todo (es : List (Sym2 V)) (arcs : List (Arc V X))
  | run (es : List (Sym2 V)) (arcs : List (Arc V X))
      (z : X) (k : ℕ) (stack : List (Inspection.Task V))

variable {V X : Type}

def Compact (w : ℕ) (p : Plan V X) : Prop := p.1.length ≤ w ∧ p.2.length ≤ width w
instance (w : ℕ) (p : Plan V X) : Decidable (Compact w p) := by unfold Compact; infer_instance

def beginPlan (w : ℕ) : Option (Plan V X) → Tick V (Desk V X)
  | none => .inl false
  | some p => if Compact w p then .inr (none,.todo p.1 p.2) else .inl false

variable {c : Sheet} {n : ℕ} [NeZero n] (s : c.Station n) (C : Dial (Fin n))
    (G : SimpleGraph (Fin n))

def step : Scribe (Fin n) (Desk (Fin n) (c.Seed n))
  | .boot a b => (route (calls s C G) a b c.H c.w).send (beginPlan c.w)
  | .todo _ [] => ret (.inl true)
  | .todo es (⟨_,v,none⟩ :: rest) => ret (.inr (some v,.todo es rest))
  | .todo es (⟨u,v,some z⟩ :: rest) =>
    let m := s.machine C (sub G es) z
    ret (.inr (none,.run es rest z (c.ticks n) [m.beginAt c.l u v]))
  | .run _ _ _ 0 _ => ret (.inl false)
  | .run es rest z (k+1) st =>
    ((s.machine C (sub G es) z).replay st).send
      (Scribe.enter (Desk.run es rest z k) (.todo es rest))

abbrev Film (V : Type) := Paid (Bool × List V)

/-- Observation law, used only to prove the stream equations. -/
def showArcs (es : List (Sym2 (Fin n))) : List (Arc (Fin n) (c.Seed n)) → Film (Fin n)
  | [] => ret (true,[])
  | ⟨_,v,none⟩ :: rest => (showArcs es rest).send (Scribe.append (some v))
  | ⟨u,v,some z⟩ :: rest =>
    (s.print C (sub G es) u v z).seq (Scribe.chain (showArcs es rest))

def showPlan : Option (Plan (Fin n) (c.Seed n)) → Film (Fin n)
  | none => ret (false,[])
  | some p => if Compact c.w p then showArcs s C G p.1 p.2 else ret (false,[])

def film (a b : Fin n) : Film (Fin n) :=
  (route (calls s C G) a b c.H c.w).seq (showPlan s C G)

def ticks (c : Sheet) (n : ℕ) := width c.w*(c.ticks n+2)+2

def print (a b : Fin n) := (step s C G).run (ticks c n) (.boot a b)

end PathPrinting.Blocks.Portal
