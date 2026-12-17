module

public import PathPrinting.ArborPanelPublic
public import PathPrinting.ArborRefine

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

variable {n a p b k r l w D : ℕ} {A X T Z : Type} {B : Adapter (Fin n) A p r l}
  (s : Fin n) (P : Selector.Pinout (digits n) B) (C : Chip (naming n) B T Z)
  (W : Word (digits n+p) → Word r)

namespace Front
variable (R : Front n p) (V : BusView n (digits n) p R.span)
  (d : Bits.Driver b k) (hw : Bits.width b ≤ w) (m : Bits.Duo 7 w)
  (post : Option (Sym2 (Fin n)) → X) (null : X)

/-- Execute the decoder on raw replies, including the final fetch.
Neither it nor the latch connects to the raw address wires. -/
def contact : Result (R.Floor b k r l) X :=
  let H := V.face (naming n)
  let S := C.reader P s V.keep V.panel
  let O := fun y : Chip.Aux Z (digits n) p R.span => Selector.raw W y.1
  let t := S.drive H O d hw m
  let f := S.decode H O
  ⟨t.2.1 + f.1,R.extra H (Ripple.total b k d.cost),
    Ripple.flatten (t.2.2 (Ripple.expand (R.begin b k r l))),
    R.finish b k post null f.2⟩

theorem contact_spec [Fintype Z] (hc : C.Fits) (hd : R.span ≤ 27*digits n) :
    let x := R.routed s P W V d hw m post null
    let y := R.contact s P C W V d hw m post null
    Reader.Within (Chip.factor (digits n) p l) x.counts y.counts ∧
      y = {x with counts := y.counts} := by
  have hr := hc.refines P s V.keep V.mark (Selector.raw W) V.panel hd
  obtain ⟨_,hg,he⟩ := hr.drive d hw m
  refine ⟨hg.add hr.decode_count,?_⟩
  dsimp only [routed,contact,BusView.face]
  rw [hr.decode_eq,he]

end Front

namespace Event

def retag (c : Reader.Counts) : {X : Type} → Event n a X → Event n a X
  | _, .pure x => .pure x
  | _, .toss => .toss
  | _, @read _ _ I _ inst y => @read _ _ I _ inst {y with counts := c}

theorem retag_normal (x : Event n a X) (c : Reader.Counts) :
    (x.retag c).Normal ↔ x.Normal := by cases x <;> rfl

theorem retag_sample (x : Event n a X) (c : Reader.Counts) (h : x.Normal) :
    (x.retag c).sample ((x.retag_normal c).mpr h) = x.sample h := by cases x <;> rfl

theorem retag_self (x : Event n a X) : x.retag x.fee = x := by cases x <;> rfl

end Event

end PathPrinting.Forest.Arbor
