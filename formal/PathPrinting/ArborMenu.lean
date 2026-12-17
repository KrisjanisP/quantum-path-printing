module

public import PathPrinting.ArborPlan
public import PathPrinting.StreamPower

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open SeedWalk CutPlan Direction

abbrev names (V : Type) [Fintype V] := width (Fintype.card V)
abbrev tags (V : Type) [Fintype V] (a : ℕ) := trials (confidence (Fintype.card V) (a+3))
abbrev rows (V : Type) [Fintype V] (a : ℕ) := listSize (Fintype.card V) (a+3)
abbrev Symbol (V : Type) [Fintype V] (a : ℕ) := CurrentPair (Fintype.card V) a
abbrev Label (V : Type) [Fintype V] (a : ℕ) := Code (names V) (tags V a)
abbrev Frames (V : Type) [Fintype V] (a : ℕ) := Stack (names V) (tags V a)
abbrev Dates (V : Type) [Fintype V] (a : ℕ) := Fin (rows V a) → ℕ

/-- Every component address specifies an ancestor using the current
stamps. The anchor stays fixed even during a multi-edge count. -/
structure Site (V : Type) [Fintype V] (a : ℕ) where
  T : ℕ
  z : Symbol V a
  A : Dates V a
  i : ℕ
  x : V

inductive Mark (d : ℕ) where
  | escape (inner : ℕ)
  | one (j : Fin d)
  | batch (disabled : Finset (Fin d))

/-- Alphabet at the component-call interface. Neither an input graph
nor a probability distribution is part of an instruction. -/
inductive Call (V : Type) [Fintype V] (a : ℕ) where
  | scale
  | draw
  | root (T : ℕ) (z : Symbol V a)
  | edge (u : Site V a) (mark : Mark (rows V a)) (x y : V)
  | estimate (u : Site V a)
  | read (u : Site V a) (b : Label V a)
  | tag (u : Site V a) (x y : V) (U B : ℕ)

variable {V : Type} [Fintype V] {a : ℕ}

abbrev Reply : Call V a → Type
  | .scale => ℕ
  | .draw => Symbol V a
  | .root .. => Bool
  | .edge .. => Option (V × V)
  | .estimate .. => ℕ
  | .read .. => Option ℕ
  | .tag .. => Option (Label V a)

/-- Only use `Dialogue` as syntax. The fresh interpreter supplies both
replies and prices. There is no deterministic sample world here. -/
abbrev alphabet (V : Type) [Fintype V] (a : ℕ) : Menu Empty :=
  ⟨Call V a,Reply,fun _ e => Empty.elim e,fun _ => 0⟩

abbrev Script (V : Type) [Fintype V] (a : ℕ) := Dialogue (alphabet V a)

def ask (i : Call V a) : Script V a (Reply i) :=
  Dialogue.request (alphabet V a) i

theorem serve_ask (f : ∀ i : Call V a, Paid (Reply i)) (i : Call V a) :
    (ask i).serve f = f i :=
  Dialogue.serve_request (q := alphabet V a) f i

end PathPrinting.Forest.Arbor
