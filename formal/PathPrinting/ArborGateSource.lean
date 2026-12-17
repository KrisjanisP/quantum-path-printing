module

public import PathPrinting.ArborGateEmit
public import PathPrinting.ArborGateLinks
public import PathPrinting.ArborRawWires

@[expose] public section
namespace PathPrinting.Physical.LocalBit

set_option synthInstance.maxSize 512

variable {u p r l : ℕ}

abbrev ChipIn (u p r l : ℕ) := Fin (1+(u+p)) ⊕ Fin r ⊕ (Fin l × Fin r)

def chipIn (w : Word (1+(u+p))) (ys : Replies r l) : Bits (ChipIn u p r l) :=
  glue w (glue ys.1 fun t => ys.2 t.1 t.2)

def packetVertex (p : ℕ) (i : Fin u) : Fin (1+(u+p)) :=
  Fin.natAdd 1 (Fin.castAdd p i)

def packetPort (u : ℕ) (i : Fin p) : Fin (1+(u+p)) :=
  Fin.natAdd 1 (Fin.natAdd u i)

def packetFlag (u p : ℕ) : Fin (1+(u+p)) :=
  Fin.castAdd (u+p) (0 : Fin 1)

/-- Slot replies already have the complete flag, vertex and port payload. -/
def slotLink : EmitIn u p → Link (ChipIn u p (1+(u+p)) 0)
  | .inl i => .bit (.inr (.inl (packetVertex p i)))
  | .inr (.inl ()) => .bit (.inr (.inl (packetFlag u p)))
  | .inr (.inr (.inl ())) => .const true
  | .inr (.inr (.inr i)) => .bit (.inr (.inl (packetPort u i)))

/-- Matrix replies supply only the lead flag; the request exchanges row and column. -/
def matrixLink : EmitIn u u → Link (ChipIn u u 1 0)
  | .inl i => .bit (.inl (packetPort u i))
  | .inr (.inl ()) => .bit (.inr (.inl 0))
  | .inr (.inr (.inl ())) => .const true
  | .inr (.inr (.inr i)) => .bit (.inl (packetVertex u i))

private theorem slotLinked (w : Word (1+(u+p))) (ys : Replies (1+(u+p)) 0) :
    linked slotLink (chipIn w ys) = emitIn (Emit.fromSlot (u := u) (p := p) ys.1) := by
  funext i
  rcases i with i | (⟨⟩ | (⟨⟩ | i))
  · exact (Link.read_bit _ _).trans (Emit.fromSlot_vertex_bit ys.1 i).symm
  · exact (Link.read_bit _ _).trans (Emit.fromSlot_lead_bit ys.1).symm
  · exact Link.read_const _ true
  · exact (Link.read_bit _ _).trans (Emit.fromSlot_port_bit ys.1 i).symm

private theorem matrixLinked (w : Word (1+(u+u))) (ys : Replies 1 0) :
    linked matrixLink (chipIn w ys) =
      emitIn (Emit.fromMatrix (Ingress.rawRequest (u := u) (p := u) w).2
        (Ingress.rawRequest (u := u) (p := u) w).1 (ys.1 0)) := by
  funext i
  rcases i with i | (⟨⟩ | (⟨⟩ | i))
  · exact (Link.read_bit _ _).trans (Emit.fromSlot_port_bit w i).symm
  · exact Link.read_bit _ _
  · exact Link.read_const _ true
  · exact (Link.read_bit _ _).trans (Emit.fromSlot_vertex_bit w i).symm

def slotGate (g : Emit.Gate u p) : Gate (ChipIn u p (1+(u+p)) 0) (EmitRail u p) :=
  (emitGate g).link slotLink

def matrixGate (g : Emit.Gate u u) : Gate (ChipIn u u 1 0) (EmitRail u u) :=
  (emitGate g).link matrixLink

theorem slotGate_act (w : Word (1+(u+p))) (ys : Replies (1+(u+p)) 0)
    (g : Emit.Gate u p) (z : Emit.Label u p) :
    (slotGate g).act (chipIn w ys) (emitBank u p z) =
      emitBank u p (g.act (Emit.fromSlot ys.1) z) := by
  rw [slotGate, Gate.link_act, slotLinked]
  exact emit_act _ g z

theorem matrixGate_act (w : Word (1+(u+u))) (ys : Replies 1 0)
    (g : Emit.Gate u u) (z : Emit.Label u u) :
    (matrixGate g).act (chipIn w ys) (emitBank u u z) =
      emitBank u u (g.act (Emit.fromMatrix (Ingress.rawRequest (u := u) (p := u) w).2
        (Ingress.rawRequest (u := u) (p := u) w).1 (ys.1 0)) z) := by
  rw [matrixGate, Gate.link_act, matrixLinked]
  exact emit_act _ g z

end PathPrinting.Physical.LocalBit
