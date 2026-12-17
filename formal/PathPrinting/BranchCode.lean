module

public import PathPrinting.BranchXor
public import PathPrinting.BranchProgram

@[expose] public section
noncomputable section
namespace PathPrinting.Deferred
open Physical
variable {I A W B C V : Type} [Fintype W] [Fintype I] [Fintype B] {w : ℕ}

/-- Instantiate any measured controller with the physical word XOR.
`code` can use a work tag, for example to return a public constant on
some sectors and the supplied answer on the others. -/
def Press.wire (p : Press I A (Device W w) B C V) (code : C → W → A → Word w) :
    Press I A (Device W w) B C V := { p with query := xorAnswer code }

namespace Press
variable (p : Press I A (Device W w) B C V) (code : C → W → A → Word w)

theorem wire_apply (o : I → A) (s : C) (v : Bank I (Device W w)) (i : I) (k : W) (b : Word w) :
    (p.wire code).fetch o (some s) v i (k,b) = v i (k,xorWord b (code s k (o i))) :=
  xor_apply code s (o i) (v i) k b

/-- The circuit's oracle also acts on nonblank response words. The
unused sectors of stopped branches see the identity. -/
theorem oracle_wire (T : ℕ) (a : A) (v : Bank (Shelf B T) (Device W w))
    (d : Shelf B T) (k : W) (b : Word w) :
    (p.wire code).oracle T a v d (k,b) =
      match ((p.wire code).record d.2).1 with
      | some s => v d (k,xorWord b (code s k a))
      | none => v d (k,b) := by
  change ((p.wire code).action ((p.wire code).record d.2).1 a (v d)) (k,b) = _
  cases ((p.wire code).record d.2).1 with
  | none => rfl
  | some s => exact xor_apply code s a (v d) k b

end Press
end PathPrinting.Deferred
