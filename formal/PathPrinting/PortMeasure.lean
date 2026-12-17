module

public import PathPrinting.PortReceipt
public import PathPrinting.PortDraw
public import PathPrinting.WalkReadout

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph Physical Forest Slots Schedule
open scoped GraphFlow

variable {V I : Type} [Fintype V] [Fintype I] {G D : SimpleGraph V}

abbrev Locations (D : SimpleGraph V) (C : Dial V) (x y : V) (H : ℕ) :=
  Idx Bool D.edgeSet
    (Layout.Spare (Search.net D) (fun u : Bool => if u then x else y) C.c H)

def Dial.terminal (C : Dial V) (D : SimpleGraph V) (x y : V) (H : ℕ)
    (read : Locations D C x y H → Option (Stamped D I)) : WalkReadout V (Option (Stamped D I)) :=
  ⟨D,C.c,H,Bool,fun i => if i then x else y,Slots.scale,signs (-1),∅,C.P.bits,read,none⟩

namespace Socket
variable (S : Socket G I)

def measure (hd : D ≤ G) (C : Dial V) (x y : V) (H : ℕ) :=
  let L := Balls.pair D C.c x y H
  let J := tick C.i
  Events.draw (S.receive hd)
    (L.finiteMinus (precisionBits J C.P.bits) (precisionStages J C.P.bits) H J)
    (L.minus_bound J C.P.bits (tick_ge _) H)

/-- Totalize the source outside the domain of recursive calls.
`feed_eq` removes this extension on every subgraph, even on faulty runs. -/
def feed : Feed V I := by
  classical
  exact fun D C x y H =>
    if hd : D ≤ G then S.measure hd C x y H else PMF.pure none

theorem feed_eq (hd : D ≤ G) (C : Dial V) (x y : V) (H : ℕ) :
    S.feed D C x y H = S.measure hd C x y H := by
  simp [feed,hd]

theorem reads (D : SimpleGraph V) (hd : D ≤ G) : Reads S.feed D S.slot := by
  intro C x y H
  rw [S.feed_eq hd,bandEdges,Slots.Layout.edgeDraw,Events.draw_map _ _ _ _ rfl]
  dsimp only [measure]
  congr 1
  exact funext (S.receive_eq hd)

/-- A Born experiment for any terminal reader agreeing on the whole
basis, including positions of probability zero. -/
theorem realizes (hd : D ≤ G) (C : Dial V) (x y : V) (H : ℕ)
    {read : Locations D C x y H → Option (Stamped D I)}
    (hr : ∀ i, read i = S.receive hd i) :
    (C.terminal D x y H read).Realizes (tick C.i) (S.feed D C x y H)
      (steps (tick C.i) C.P.bits) := by
  have he : read = S.receive hd := funext hr
  subst read
  rw [S.feed_eq hd]
  let L := C.terminal D x y H (S.receive hd)
  let J := tick C.i
  have hv : (∑ r, ‖L.state J r‖^2) = 1 :=
    Layout.fullState_two (Balls.pair D C.c x y H) (precisionBits J C.P.bits)
      (precisionStages J C.P.bits) H (1-1/J) (-1) (Or.inr rfl)
  have hw : ‖L.state J (zeroAncillas _ _)‖ ≤ 1 :=
    (Balls.pair D C.c x y H).minus_bound J C.P.bits (tick_ge _) H
  exact ⟨hv,Born.draw _ _ hv L.tag hw,rfl⟩

end Socket
end PathPrinting.Electrical
