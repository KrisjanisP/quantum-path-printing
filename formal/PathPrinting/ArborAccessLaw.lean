module

public import PathPrinting.ArborCircuit
public import PathPrinting.ArborFinish

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical
open Selector (Pinout inflate)

variable {n a p b k r l w D : ℕ} {A X : Type} {B : Adapter (Fin n) A p r l}
  (s : Fin n) (P : Pinout (digits n) B) (W : Word (digits n+p) → Word r)

namespace Front
variable (R : Front n p) (V : BusView n (digits n) p R.span)
  (d : Bits.Driver b k) (hw : Bits.width b ≤ w) (m : Bits.Duo 7 w)
  (post : Option (Sym2 (Fin n)) → X) (null : X)

/-- The oracle reads only the address wires. The same gated reader
supplies the walk turns and the final fetch. -/
def routed : Result (R.Floor b k r l) X :=
  let H := V.face (naming n)
  let S := P.reader s H
  let t := S.drive H (Selector.raw W) d hw m
  let f := S.decode H (Selector.raw W)
  ⟨t.2.1 + f.1,R.extra H (Ripple.total b k d.cost),
    Ripple.flatten (t.2.2 (Ripple.expand (R.begin b k r l))),
    R.finish b k post null f.2⟩

theorem routed_eq [DecidableEq A] (O : A → Word r) (ho : ∀ a, W (P.address a) = O a) :
    R.routed s P W V d hw m post null =
      let y := R.fire V s B O d hw m post null
      { y with counts := inflate n (digits n) p y.counts } := by
  let H := V.face (naming n)
  have h := P.simulates s H O W ho
  obtain ⟨hf,hg⟩ := V.scripts (naming n) B s (H := H) rfl O
  obtain ⟨_,hc,he⟩ := h.drive d hw m
  dsimp only [routed,fire]
  rw [hf,hg,hc,he,h.decode_eq,h.decode_count,map_add]

end Front

namespace Event

def reprice (f : Reader.Counts →+ Reader.Counts) : {X : Type} → Event n a X → Event n a X
  | _, .pure x => .pure x
  | _, .toss => .toss
  | _, @read _ _ I _ inst y => @read _ _ I _ inst {y with counts := f y.counts}

variable (f : Reader.Counts →+ Reader.Counts) (z : Event n a X)

theorem reprice_fee : (z.reprice f).fee = f z.fee := by
  cases z <;> simp only [reprice,fee,map_zero]

theorem reprice_extra : (z.reprice f).extra = z.extra := by cases z <;> rfl

theorem reprice_normal : (z.reprice f).Normal ↔ z.Normal := by cases z <;> rfl

theorem reprice_sample (h : z.Normal) :
    (z.reprice f).sample ((z.reprice_normal f).mpr h) = z.sample h := by cases z <;> rfl

end Event

variable {B : Adapter (Fin n) A (Nat.clog 2 D) r l} (t : Fin n)
    (ha : a+22 ≤ digits n) (P : Pinout (digits n) B)
    (W : Word (digits n+Nat.clog 2 D) → Word r) (m : Scratch (digits n)) (hne : s ≠ t)

def Order.route : {X : Type} → (o : Order n a X) → o.Ready → Event n a X
  | _, .save _, _ => .pure ()
  | _, .flip, _ => .toss
  | _, .walk L, h =>
    let R := L.front (Nat.clog 2 D) (Line.positive ha)
    .read (R.routed s P W (L.decode D (Fin.pos s) ha h)
      (L.engine h) (L.fits ha h) m L.post L.null)

def gated (i : Index s t ha D) : Event n a (Output i) :=
  if h : opOK i then (job i).route s ha P W m (order_sound s t _ D ⊥ hne ha i h).ready
    else (job i).unused

variable [DecidableEq A] (O : A → Word r) (ho : ∀ a, W (P.address a) = O a)

include ho in
theorem Order.route_eq (o : Order n a X) (h : o.Ready) :
    o.route s ha P W m h =
      (o.engage s ha B O m h).reprice (inflate n (digits n) (Nat.clog 2 D)) := by
  cases o with
  | save | flip => rfl
  | walk L =>
    simp only [route,engage,Line.measure,Event.reprice,Front.routed_eq s P W _ _ _ _ _ _ _ O ho]

include ho in
theorem gated_eq (i : Index s t ha D) :
    gated s t ha P W m hne i =
      (packet s ha B O m t hne i).reprice (inflate n (digits n) (Nat.clog 2 D)) := by
  unfold gated packet
  by_cases hi : opOK i
  · rw [dite_eq_left hi,dite_eq_left hi]
    exact Order.route_eq s ha P W m O ho _ _
  · rw [dite_eq_right hi,dite_eq_right hi]
    have hu {Y : Type} (o : Order n a Y) :
        o.unused = o.unused.reprice (inflate n (digits n) (Nat.clog 2 D)) := by
      cases o <;> rfl
    exact hu _

end PathPrinting.Forest.Arbor
