module

public import PathPrinting.ArborRawWires
public import PathPrinting.ArborGateLinks
public import PathPrinting.ArborGateSelect

@[expose] public section
namespace PathPrinting.Physical.LocalBit

/-- Every selector input is a constant or one bit of the raw packet or lead word. -/
structure PortsView {u p r l : ℕ} (c : Selector.Wiring (Word (1+(u+p))) u p r l) where
  first : SelectIn u p → Link (Fin (1+(u+p)) ⊕ Fin r)
  rest : Fin l → SelectIn u p → Link (Fin (1+(u+p)) ⊕ Fin r)
  first_eq : ∀ w y, linked first (glue w y) = selectIn (c.first w)
  rest_eq : ∀ i w y, linked (rest i) (glue w y) = selectIn (c.rest w y i)

variable {n u p r : ℕ}

def slotFirstLinks : SelectIn u p → Link (Fin (1+(u+p)) ⊕ Fin r)
  | .inl i => .bit (.inl (Fin.natAdd 1 (i.castAdd p)))
  | .inr (.inl _) => .const true
  | .inr (.inr (.inl _)) => .const false
  | .inr (.inr (.inr i)) => .bit (.inl (Fin.natAdd 1 (i.natAdd u)))

private theorem slotFirstLinks_eq (w : Word (1+(u+p))) (y : Word r) :
    linked slotFirstLinks (glue w y) =
      selectIn ((Ingress.rawRequest (u := u) (p := p) w).1, true, zero u,
        digits p (Ingress.rawRequest (u := u) (p := p) w).2) := by
  funext k
  rcases k with i | (_ | i | i)
  · simp only [linked, slotFirstLinks, Link.read_bit, glue]
    exact (Emit.fromSlot_vertex_bit w i).symm
  · rfl
  · rfl
  · simp only [linked, slotFirstLinks, Link.read_bit, glue]
    exact (Emit.fromSlot_port_bit w i).symm

def slotsView (h : n ≤ 2^u) (p : ℕ) : PortsView (Ingress.slots h p).wires where
  first := slotFirstLinks
  rest := fun i => i.elim0
  first_eq := by exact slotFirstLinks_eq
  rest_eq := fun i => i.elim0

def neighborsRestLinks (j : Fin (2^p)) :
    SelectIn u p → Link (Fin (1+(u+p)) ⊕ Fin (1+u))
  | .inl i => .bit (.inr (Fin.natAdd 1 i))
  | .inr (.inl _) => .bit (.inr (Fin.castAdd u (0 : Fin 1)))
  | .inr (.inr (.inl i)) => .bit (.inl (Fin.natAdd 1 (i.castAdd p)))
  | .inr (.inr (.inr i)) => .const (j.val.testBit i.val)

def neighborsView (h : n ≤ 2^u) (p : ℕ) : PortsView (Ingress.neighbors h p).wires where
  first := slotFirstLinks
  rest := neighborsRestLinks
  first_eq := by exact slotFirstLinks_eq
  rest_eq := by
    intro j w y
    funext k
    rcases k with i | (_ | i | i)
    · simp only [linked, neighborsRestLinks, Link.read_bit, glue]
      exact (Selector.candidate_bit y i).symm
    · simp only [linked, neighborsRestLinks, Link.read_bit, glue]
      exact (Selector.flag_bit y).symm
    · simp only [linked, neighborsRestLinks, Link.read_bit, glue]
      exact (Emit.fromSlot_vertex_bit w i).symm
    · simp only [linked, neighborsRestLinks, Link.read_const]
      rfl

def bitsFirstLinks (s : Fin n) : SelectIn u u → Link (Fin (1+(u+u)) ⊕ Fin 1)
  | .inl i => .bit (.inl (Fin.natAdd 1 (i.natAdd u)))
  | .inr (.inl _) => .const true
  | .inr (.inr (.inl i)) => .const (s.val.testBit i.val)
  | .inr (.inr (.inr i)) => .bit (.inl (Fin.natAdd 1 (i.castAdd u)))

def bitsView (h : n ≤ 2^u) (s : Fin n) : PortsView (Ingress.bits h s).wires where
  first := bitsFirstLinks s
  rest := fun i => i.elim0
  first_eq := by
    intro w y
    funext k
    rcases k with i | (_ | i | i)
    · simp only [linked, bitsFirstLinks, Link.read_bit, glue]
      exact (Emit.fromSlot_port_bit w i).symm
    · rfl
    · simp only [linked, bitsFirstLinks, Link.read_const]
      rfl
    · simp only [linked, bitsFirstLinks, Link.read_bit, glue]
      exact (Emit.fromSlot_vertex_bit w i).symm
  rest_eq := fun i => i.elim0

end PathPrinting.Physical.LocalBit
