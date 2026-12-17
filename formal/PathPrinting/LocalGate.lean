module

public import PathPrinting.BranchXor
public import PathPrinting.LocalModel

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred.Machine
open Physical
variable {I A W B C V : Type} [Fintype W] [Fintype I] [Fintype B] {w : ℕ}
    (m : Machine I A (Device W w) B C V) (code : C → W → A → Word w)

/-- Replace the query instruction with a fixed coherent XOR encoding.
The auxiliary work index and address are preserved. -/
def wire : Machine I A (Device W w) B C V := { m with query := xorAnswer code }

theorem wire_apply (o : I → A) (s : C) (v : Bank I (Device W w)) (i : I) (k : W) (b : Word w) :
    (m.wire code).fetch o s v i (k,b) = v i (k,xorWord b (code s k (o i))) :=
  xor_apply code s (o i) (v i) k b

end PathPrinting.Deferred.Machine
