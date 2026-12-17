module

public import PathPrinting.ArborGateStore
public import PathPrinting.ArborGateDrive

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical Physical.LocalBit

variable {n a D r l : ℕ} {A T Z M X : Type} [DecidableEq M] {s t : Fin n}
  {B : Adapter (Fin n) A (Nat.clog 2 D) r l}
  {P : Selector.Pinout (digits n) B} {C : Chip (naming n) B T Z}
  {L : Ingress.Leads P C} (H : Harness L M) (W : Word (digits n+Nat.clog 2 D) → Word r)
  (ha : a+22 ≤ digits n)

/-- Take the measured event and arithmetic charge from one serial driver.
The seven-word reference scratch is absent from the instrument. -/
def Order.instrument (s : Fin n) (ha : a+22 ≤ digits n) :
    {X : Type} → (o : Order n a X) → o.Ready → o.Stock → Event n a X × ℕ
  | _, .save _, _, _ => (.pure (),0)
  | _, .flip, _, _ => (.toss,0)
  | _, .walk J, h, v =>
    let R := J.front (Nat.clog 2 D) (Line.positive ha)
    let p := J.imprint D (Fin.pos s) ha h
    let u := H.bitPulse (Line.positive ha) p.2.1 s p.2.2 p.1 W
    let z := Reader.Pulse.serial u (J.input h) J.stages v
    let y := H.reportPair (Line.positive ha) p.2.1 s p.1 W
    (.read (⟨z.2.1 + y.1,R.bitReserve p.1 z.1.1,
       Ripple.flatten (z.2.2 (Ripple.expand (R.powerOn J.width J.stages r l))),
       R.serialReport J.width J.stages J.post J.null y.2⟩ : Result (R.Floor J.width J.stages r l) _),
      z.1.2)

theorem Order.instrument_eq (m : Scratch (digits n)) (o : Order n a X) (h : o.Ready)
    (v : o.Stock) :
    o.instrument H W s ha h v =
      (o.bitRead H W m s ha h,o.chalk Bits.immediate.indexed h (o.toDirty v)) := by
  cases o with
  | save | flip => rfl
  | walk J =>
    change J.Ready at h
    change Bits.Flat.Store (Bits.width J.width) at v
    dsimp only [instrument,bitRead,chalk,toDirty,Line.engine]
    rw [Reader.Pulse.serial_drive _ _ _ _ (J.fits ha h) m,Harness.reportPair_eq,
      Front.serialReport_eq]

theorem Order.instrument_bounds (s : Fin n) (o : Order n a X) (h : o.Ready) (v : o.Stock) :
    (o.instrument H W s ha h v).2 ≤ pencil (digits n)*o.wordTicks ∧
      o.blankOps ≤ blankRate n ∧ Nat.card o.Stock ≤ 2^(880*digits n) := by
  rw [o.instrument_eq H W ha (fun _ _ => false) h v,blankOps_eq]
  exact ⟨chalk_le _ (arithmetic ha _ o) h _,blank_le ha _ h,stock_card ha o h⟩

end PathPrinting.Forest.Arbor
