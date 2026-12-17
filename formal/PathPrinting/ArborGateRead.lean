module

public import PathPrinting.ArborGatePulse
public import PathPrinting.ArborZeroFeed

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical Physical.LocalBit

variable {n a D p d r l : ℕ} {A T Z M X : Type} [DecidableEq M] {s t : Fin n}
  {B : Adapter (Fin n) A (Nat.clog 2 D) r l}
  {P : Selector.Pinout (digits n) B} {C : Chip (naming n) B T Z}
  {L : Ingress.Leads P C} (H : Harness L M) (W : Word (digits n+Nat.clog 2 D) → Word r)
  (m : Scratch (digits n)) (hne : s ≠ t) (ha : a+22 ≤ digits n)

def Front.bitReserve (R : Front n p) (J : Panel n (digits n) p d) (z : Ripple.Bill) :
    Reader.Counts :=
  ((Primer.program R.loader).length + 1 + z.extra + z.toggles + z.turns*shellH J,
    z.turns*4+2)

theorem Front.bitReserve_eq (R : Front n p) (J : Panel n (digits n) p R.span) (z : Ripple.Bill) :
    R.bitReserve J z = R.reserve J z := by
  rw [bitReserve,shellH_eq]
  rfl

/-- Use the instrument with fixed-tap scripts in every turn and in the
last fetch, and count the individual signed gates and rotations. -/
def Order.bitRead (s : Fin n) (ha : a+22 ≤ digits n) :
    {X : Type} → (o : Order n a X) → o.Ready → Event n a X
  | _, .save _, _ => .pure ()
  | _, .flip, _ => .toss
  | _, .walk J, h =>
    let R := J.front (Nat.clog 2 D) (Line.positive ha)
    let v := J.imprint D (Fin.pos s) ha h
    let c := J.engine h
    let u := H.bitPulse (Line.positive ha) v.2.1 s v.2.2 v.1 W
    let z := Reader.Pulse.drive u c (J.fits ha h) m
    let y := H.bitIndicate (Line.positive ha) v.2.1 s v.1 W
    .read (⟨z.2.1 + y.1,R.bitReserve v.1 (Ripple.total J.width J.stages c.cost),
      Ripple.flatten (z.2.2 (Ripple.expand (R.powerOn J.width J.stages r l))),
      R.report J.width J.stages J.post J.null y.2⟩ : Result (R.Floor J.width J.stages r l) _)

theorem Order.bitRead_spec (o : Order n a X) (h : o.Ready) :
    let x := o.zeroRead L W m s ha h
    let y := o.bitRead H W m s ha h
    Reader.Within 5 x.fee y.fee ∧ y = x.retag y.fee := by
  cases o with
  | save | flip => exact ⟨Reader.Within.zero,rfl⟩
  | walk J =>
    change J.Ready at h
    let v := J.imprint D (Fin.pos s) ha h
    have ht := H.bitPulse_spec (Line.positive ha) v.2.1 s v.2.2 v.1 W
    have hy := H.bitIndicate_spec (Line.positive ha) v.2.1 s v.1 W
    obtain ⟨_,hc,he⟩ := Reader.Pulse.within ht.1 ht.2 (J.engine h) (J.fits ha h) m
    refine ⟨hc.add hy.1,?_⟩
    dsimp only [zeroRead,bitRead,Event.retag,Event.fee]
    rw [he,hy.2,Front.bitReserve_eq]

def bitFeed : Feed s t ha D := Feed.install hne ha (Order.bitRead H W m s ha)

end PathPrinting.Forest.Arbor
