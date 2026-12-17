module

public import PathPrinting.PortalLoop
public import PathPrinting.PortalTrail

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open SimpleGraph Kruskal Finset Paid

abbrev Plan (V X : Type) := List (Sym2 V) × List (Arc V X)
abbrev Survey (V X : Type) := List (Sym2 V) → Reader V X

def width (w : ℕ) := 2+2*w
def tests (w : ℕ) := (w+1)*width w*width w

variable {V X : Type} [LinearOrder V] {G : SimpleGraph V} {a b : V} {H w : ℕ}
    {es : List (Sym2 V)} {R : Replay V X} {t : Table V X}

/-- On every reply, including a faulty one, only this many labels
can be visited when recovering the chain. -/
def recover (a b : V) (es : List (Sym2 V)) (t : Table V X) : Plan V X :=
  (es,trace a t (points a b es).card b [])

theorem recover_size (h : es.length ≤ w) :
    (recover a b es t).2.length ≤ width w := by
  have hl := trace_length a t (points a b es).card b []
  simp only [List.length_nil,add_zero] at hl
  exact hl.trans ((points_card ..).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) _))

theorem Goal.lift (h : Goal G a b es H R t) :
    ∃ p : G.Walk a b, p.length = G.dist a b ∧ Spells R (recover a b es t).2 p.support.tail := by
  obtain ⟨W,hb,hs⟩ := h
  have hw : W ⊆ points a b es := fun _ h => (hs.settled _ h).1
  obtain ⟨p,hp,hl⟩ := hs.lift hb (card_le_card hw)
  exact ⟨p,hp.trans (hs.settled _ hb).2.2,by simpa [recover] using hl [] [] .nil⟩

/-- Drop every table and its seeds on a restart. In the successful
pass keep only the deletion list and the ordered winning arcs. -/
def search (read : Survey V X) (a b : V) (H : ℕ) :
    ℕ → List (Sym2 V) → Paid (Option (Plan V X))
  | 0, _ => ret none
  | k+1, es => (pass (read es) a b es H).seq fun
    | .abort => ret none
    | .remove e => search read a b H k (e :: es)
    | .done t => ret (some (recover a b es t))

def route (read : Survey V X) (a b : V) (H w : ℕ) :=
  search read a b H (w+1) []

end PathPrinting.Blocks.Portal
