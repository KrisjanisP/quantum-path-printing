module

public import PathPrinting.ArborGateDeck
public import PathPrinting.ArborGateParse
public import PathPrinting.ArborGateViewPort
public import PathPrinting.ArborGateCast
public import PathPrinting.ArborGateMask
public import PathPrinting.ArborTraversal

@[expose] public section
namespace PathPrinting.Physical.LocalBit

set_option synthInstance.maxSize 2048

abbrev ReplyRail (r l : ℕ) := Fin r ⊕ Fin l × Fin r
abbrev BayRail (d r l : ℕ) := (Fin d ⊕ Fin d) ⊕ ReplyRail r l
abbrev Rack (M G : Type) (u p q d r l : ℕ) :=
  BayRail d r l ⊕ SelectRail u p ⊕ ParseRail u p q ⊕ M ⊕ G

def replyBank (r l : ℕ) : Replies r l ≃ Bits (ReplyRail r l) :=
  join (Equiv.refl _) (rows _ (Equiv.refl _))

def bayBank (d r l : ℕ) : Bay d r l ≃ Bits (BayRail d r l) :=
  join (join (Equiv.refl _) (Equiv.refl _)) (replyBank r l)

variable {A M G T Z R : Type} {n u p q d r l : ℕ}
  {h : n ≤ 2^u} {B : Adapter (Fin n) A p r l}
  {P : Selector.Pinout u B} {C : Chip h B T Z}

/-- Use the same coordinates for every access, including those executed
backwards. A decoder presents its output by wire names, never a lookup. -/
structure Harness (L : Ingress.Leads P C) (M : Type) [DecidableEq M] where
  view : PortsView L.wires
  bank : Z ≃ Bits M
  pin : Fin (1+(u+p)) → M
  gate : T → Gate (ChipIn u p r l) M
  read : ∀ z i, bank z (pin i) = C.peek z i
  acts : ∀ w ys g z, (gate g).act (chipIn w ys) (bank z) = bank (L.act w ys g z)

def slotHarness (h : n ≤ 2^u) (p : ℕ) : Harness (Ingress.slots h p) (EmitRail u p) :=
  ⟨slotsView h p,emitBank u p,fun i => .inr (.inr i),slotGate,fun _ _ => rfl,slot_act h p⟩

def matrixHarness (h : n ≤ 2^u) (s : Fin n) : Harness (Ingress.bits h s) (EmitRail u u) :=
  ⟨bitsView h s,emitBank u u,fun i => .inr (.inr i),matrixGate,fun _ _ => rfl,matrix_act h s⟩

def listHarness (h : n ≤ 2^u) (p : ℕ) : Harness (Ingress.neighbors h p) (BoardRail u p) :=
  ⟨neighborsView h p,boardBank u p,fun i => .inr (.inr (.inr i)),listGate,
   fun _ _ => rfl,list_act h p⟩

def rack (u p q d r l : ℕ) (e : Z ≃ Bits M) (f : R ≃ Bits G) :
    Attached (Ingress.Socket Z R u p q) (Word d) r l d ≃ Bits (Rack M G u p q d r l) :=
  join (bayBank _ _ _) (join (selectBank _ _) (join (parseBank _ _ _) (join e f)))

theorem rack_apply (e : Z ≃ Bits M) (f : R ≃ Bits G) (x v : Word d) (ys : Replies r l)
    (z : Selector.Label u p) (w : Ingress.Bank u p q) (a : Z) (t : R) :
    rack u p q d r l e f (((x,v),ys),z,w,a,t) =
      glue (glue (glue x v) (replyBank r l ys))
        (glue (selectBank u p z) (glue (parseBank u p q w) (glue (e a) (f t)))) := rfl

end PathPrinting.Physical.LocalBit
