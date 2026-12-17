module

public import PathPrinting.InspectSweep
public import PathPrinting.ScribeLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection
open Paid

/-- Pending replay commands. A piece stores its remaining levels,
remaining cuts and two pins. A write command has no continuation data. -/
inductive Task (V : Type)
  | piece (n f : ℕ) (a b : V)
  | write (v : V)

namespace Gauge
open PathPrinting.Blocks.Inspection.Task
variable {V : Type} [DecidableEq V]

def beginAt (g : Gauge V) (n : ℕ) (a b : V) := piece n g.budget a b

def resume (g : Gauge V) (j f : ℕ) (a b : V) (s : List (Task V)) :
    Option (V × V) → List (Task V)
  | none => g.beginAt j a b :: s
  | some (u,v) => g.beginAt j a u :: write v :: piece (j+1) f v b :: s

/-- Replay consults only the saved key order and prefix probes.
It writes the far endpoint of each cut between its two children. -/
def replay (g : Gauge V) : Scribe V (List (Task V))
  | [] => ret (.inl true)
  | write v :: s => ret (.inr (some v,s))
  | piece 0 _ _ _ :: s => ret (.inr (none,s))
  | piece (j+1) 0 a b :: s => ret (.inr (none,g.beginAt j a b :: s))
  | piece (j+1) (f+1) a b :: s =>
    (g.locate j a b).send (fun e => .inr (none,g.resume j f a b s e))

theorem replay_runs {g : Gauge V} {Q : Pricing} {C : ℕ}
    (hs : ∀ i a b, Builds Q (g.step i a b) ∧ Bound (g.step i a b) C) (s : List (Task V)) :
    Builds Q (g.replay s) ∧ Bound (g.replay s) (g.budget*C) := by
  unfold replay
  split
  · exact ⟨Builds.ret _ _,ret_bound _ _⟩
  · exact ⟨Builds.ret _ _,ret_bound _ _⟩
  · exact ⟨Builds.ret _ _,ret_bound _ _⟩
  · exact ⟨Builds.ret _ _,ret_bound _ _⟩
  · rename_i j f a b s
    have hl : Builds Q (g.locate j a b) ∧ Bound (g.locate j a b) (g.budget*C) :=
      find_runs (key := g.key) (k := g.cut j) (fun x y => (hs j x y).1)
        (fun x y => (hs j x y).2) g.budget a b
    exact ⟨hl.1.send _,hl.2.send _⟩

end Gauge
end PathPrinting.Blocks.Inspection
