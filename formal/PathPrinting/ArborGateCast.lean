module

public import PathPrinting.ArborGateBoard

@[expose] public section
namespace PathPrinting.Physical.LocalBit

set_option synthInstance.maxSize 512

variable {n u : ℕ}

theorem slot_act (h : n ≤ 2^u) (p : ℕ) (w : Word (1+(u+p)))
    (ys : Replies (1+(u+p)) 0) (g : Emit.Gate u p) (z : Emit.Label u p) :
    (slotGate g).act (chipIn w ys) (emitBank u p z) =
      emitBank u p ((Ingress.slots h p).act w ys g z) :=
  slotGate_act w ys g z

theorem matrix_act (h : n ≤ 2^u) (s : Fin n) (w : Word (1+(u+u)))
    (ys : Replies 1 0) (g : Emit.Gate u u) (z : Emit.Label u u) :
    (matrixGate g).act (chipIn w ys) (emitBank u u z) =
      emitBank u u ((Ingress.bits h s).act w ys g z) :=
  matrixGate_act w ys g z

theorem list_act (h : n ≤ 2^u) (p : ℕ) (w : Word (1+(u+p)))
    (ys : Replies (1+u) (2^p)) (g : Emit.Stroke u p) (z : Emit.Board u p) :
    (listGate g).act (chipIn w ys) (boardBank u p z) =
      boardBank u p ((Ingress.neighbors h p).act w ys g z) :=
  listGate_act w ys g z

end PathPrinting.Physical.LocalBit
