module

public import PathPrinting.ArborVotes
public import PathPrinting.ArborPipe

@[expose] public section
noncomputable section
namespace PathPrinting.Forest
open Dialogue
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)

def Terminal.counts (I : Type) (J n : ℕ) : Decoder (Terminal.menu I J n) where
  Code _ := Fin (n+1)
  cast _ h := (h.val:ℝ)/(n:ℝ)

def Search.labelCounts (I : Type) (r n : ℕ) : Decoder (Q.labelMenu I r n) where
  Code _ := Fin (n+1)
  cast _ h := (h.val:ℝ)/(n:ℝ)

def Search.edgeCounts (n k : ℕ) : Decoder (Q.edgeMenu n k) where
  Code := Sum.elim (fun _ => Fin (n+1)) (fun _ => Option G.edgeSet)
  cast
    | .inl _, h => ((h : Fin (n+1)).val:ℝ)/(n:ℝ)
    | .inr _, e => e

abbrev Search.CountScan (n k : ℕ) := Dialogue (Q.edgeCounts n k).menu
abbrev Search.CountLabel (r n : ℕ) (I : Type) := Dialogue (Q.labelCounts I r n).menu

end PathPrinting.Forest
