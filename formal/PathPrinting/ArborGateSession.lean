module

public import PathPrinting.ArborGateInstrument

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical Physical.LocalBit

variable {n a D r l K V : ℕ} {A T Z M : Type} [DecidableEq M] {s t : Fin n}
  {B : Adapter (Fin n) A (Nat.clog 2 D) r l}
  {P : Selector.Pinout (digits n) B} {C : Chip (naming n) B T Z}
  {L : Ingress.Leads P C} (H : Harness L M) (W : Word (digits n+Nat.clog 2 D) → Word r)
  (hne : s ≠ t) (ha : a+22 ≤ digits n)

/-- No oracle, output prefix, gate count or history is used to pick the
initial bank. The same instrument also works with arbitrary old bits. -/
def serialTick (i : Index s t ha D) : Event n a (Output i) × ℕ :=
  if h : opOK i then
    (job i).instrument H W s ha (order_sound s t _ D ⊥ hne ha i h).ready (job i).clear
  else ((job i).unused,0)

def serialFeed : Feed s t ha D := fun i => (serialTick H W hne ha i).1

def serialBill (i : Index s t ha D) : Columns × ℕ :=
  let z := serialTick H W hne ha i
  (((((z.1.fee,z.1.extra,coin i,0),(job i).wordTicks),1),z.2),(job i).blankOps)

def serialMeter (R : Rig s t ha D) (g : Feed.Normal (serialFeed H W hne ha))
    (hk : K ≤ population n) (hm : V ≤ 2*(population n)^2) : Paid (Meter n) :=
  R.console.replay (fun i => (serialFeed H W hne ha i).sample (g i))
    (serialBill H W hne ha) (((((0,0,0,1),0),0),0),0)
    (streamFuel (population n)) none (allowance ha hk hm)

def referenceDeck (s t : Fin n) (ha : a+22 ≤ digits n) (D : ℕ) : Dirty s t ha D :=
  fun i => (job i).toDirty (job i).clear

theorem serialTick_eq (m : Scratch (digits n)) (i : Index s t ha D) :
    serialTick H W hne ha i = (bitFeed H W m hne ha i,
      chalk Bits.immediate.indexed (referenceDeck s t ha D) hne i) := by
  unfold serialTick bitFeed Feed.install chalk
  by_cases h : opOK i
  · simp only [dite_eq_left h]
    exact Order.instrument_eq H W ha m _ _ _
  · simp only [dite_eq_right h]

theorem serialFeed_eq (m : Scratch (digits n)) :
    serialFeed H W hne ha = bitFeed H W m hne ha := by
  funext i
  exact congrArg Prod.fst (serialTick_eq H W hne ha m i)

theorem serialBill_eq (R : Rig s t ha D) (he : R.engine = Bits.immediate.indexed)
    (i : Index s t ha D) :
    serialBill H W hne ha i =
      (Feed.bill hne R (referenceDeck s t ha D) (serialFeed H W hne ha) i,(job i).blankFee) := by
  have hm := congrArg Prod.snd (serialTick_eq H W hne ha (fun _ _ => false) i)
  dsimp only [serialBill,Feed.bill,serialFeed]
  rw [Order.blankOps_eq,he,hm]

theorem serialMeter_eq (R : Rig s t ha D) (he : R.engine = Bits.immediate.indexed)
    (g : Feed.Normal (serialFeed H W hne ha)) (hk : K ≤ population n)
    (hm : V ≤ 2*(population n)^2) :
    serialMeter H W hne ha R g hk hm =
      Feed.meter hne R (referenceDeck s t ha D) (serialFeed H W hne ha) g hk hm := by
  unfold serialMeter Feed.meter
  rw [funext (serialBill_eq H W hne ha R he)]

end PathPrinting.Forest.Arbor
