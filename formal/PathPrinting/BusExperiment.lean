module

public import PathPrinting.IndexTable
public import PathPrinting.QueryTable

@[expose] public section
noncomputable section
namespace PathPrinting.Forest
open Physical
open scoped GraphFlow

variable {n a w u j r l D : ℕ} {A S X : Type} [DecidableEq A]
  {G : SimpleGraph (Fin n)} {s t : Fin n} {p : G.Walk s t}
  {T : Option ℕ} {μ : PMF X} {c : Fin n → ℕ}

namespace ClockReading.Device
variable {z : ClockReading p a c T X μ w} (b : z.Device j)
  {d : z.Engine} (hd : z.Priced u d) (h : n ≤ 2^u)
  (R : BusView n u j b.deck.rig.width) (B : Adapter (Fin n) A j r l)
  (O : A → Word r) (m : Scratch u)

/-- Use the decoded panel both in the walk and for the final fetch.
The loader, arithmetic driver and postprocessing still come from the row. -/
def fromBus : Scratch u × Reader.Counts × (b.Basis r l → ℝ) × (b.Basis r l → X) :=
  let t := (R.reader h B s).drive (R.face h) O d hd.fits m
  let f := R.decode h B s O
  (t.1,t.2.1 + f.1,Ripple.flatten (t.2.2 (Ripple.expand (b.start r l))),fun y =>
    let aux := (y.2.2.1,y.2.2.2.1.1)
    let ans := f.2 y.2.2.2.2.1.1
    onBlank (Slots.zeroAncillas z.wordBits z.stages) b.post z.readout.null (aux,ans))

theorem fromBus_eq (he : R.face h = b.deck.face) :
    b.fromBus hd h R B O m = b.experiment hd (Reader.build b.deck.face B s) O m := by
  obtain ⟨hr,hf⟩ := R.scripts h B s he O
  rw [fromBus,he,hr,hf]
  rfl

variable {b h R B O} {P : Ports G j} (hv : b.Valid P (indexLabel h))
  (hb : B.Supplies O P) (he : R.face h = b.deck.face)

include hv hb he in
theorem Valid.bus_signal :
    let y := b.fromBus hd h R B O m
    BornOn y.2.2.1 y.2.2.2 μ := by
  rw [fromBus_eq _ _ _ _ _ _ _ he]
  exact hv.signal hd hb (Reader.build_fits _ _ _) m

def Valid.busMeasure (hv : b.Valid P (indexLabel h)) (hb : B.Supplies O P)
    (he : R.face h = b.deck.face) (m : Scratch u) : Scratch u × Reader.Counts × PMF X :=
  let y := b.fromBus hd h R B O m
  (y.1,y.2.1,BornOn.observe y.2.2.1 y.2.2.2 (hv.bus_signal hd m hb he).1)

theorem Valid.busMeasure_eq :
    hv.busMeasure hd hb he m = hv.measureBoth hd hb (Reader.build_fits _ _ _) m := by
  have hr := b.fromBus_eq hd h R B O m he
  have hx := congrArg Prod.fst hr
  have hy := congrArg Prod.fst (congrArg Prod.snd hr)
  exact Prod.ext hx (Prod.ext hy
    ((hv.bus_signal hd m hb he).observe_eq.trans
      (hv.signal hd hb (Reader.build_fits _ _ _) m).observe_eq.symm))

theorem Valid.bus_pulse : Pulse (Fin n) X (hv.busMeasure hd hb he m).2.2 w := by
  rw [Valid.busMeasure_eq]
  exact hv.query_pulse hd hb (Reader.build_fits _ _ _) m
end ClockReading.Device

namespace ClockCommand
variable {P : Ports G (Nat.clog 2 D)}
  {B : Adapter (Fin n) A (Nat.clog 2 D) r l} {O : A → Word r}
  (hb : B.Supplies O P) {ht : T.getD 0 ≤ 8*Fintype.card (Fin n)}
  {ha : a+22 ≤ Nat.clog 2 (Fintype.card (Fin n))} {x : InputWord n a}

def fromWord (hb : B.Supplies O P) :
    (q : ClockCommand p a (fun _ => slotCapacity D) T S) → (d : q.Engine) →
    q.Priced (Nat.clog 2 (Fintype.card (Fin n))) d →
    (b : q.ModuleAt (Nat.clog 2 D)) → q.Installed P (indexLabel (naming n)) b →
    q.Numbered ht ha x b → Scratch (Nat.clog 2 (Fintype.card (Fin n))) →
      FlatOp (Instruction (Fin n) (PairSlot (Fin n) a)) (Fin n)
        (S × Scratch (Nat.clog 2 (Fintype.card (Fin n)))) × Reader.Counts
  | .read (w := w) z next, _, hd, b, h, he, m =>
    let R := interpretBus (naming n) (Nat.zero_lt_of_lt s.isLt) ht ha
      (Nat.clog 2 D) b.deck.rig.width x
    let hv : ClockReading.Device.Valid (z := z) b P (indexLabel (naming n)) := h
    let hf : R.face (naming n) = b.deck.face := he
    let y := hv.busMeasure hd hb hf m
    (.ask y.2.2 w (.read (hv.bus_pulse hd m hb hf)) (fun i => (next i,y.1)),y.2.1)
  | .halt b w, _, _, _, _, _, _ => (.halt b w,0)
  | .go v w y, _, _, _, _, _, m => (.go v w (y,m),0)
  | .seed next, _, _, _, _, _, m =>
    (.ask _ 0 (fairPair_seed (Fin n) a) (fun i => (next i,m)),0)

private theorem ask_eq_counts {y y' : Scratch u × Reader.Counts × PMF X} (hy : y = y')
    (h : Pulse (Fin n) X y.2.2 w) (h' : Pulse (Fin n) X y'.2.2 w) (next : X → S) :
    ((FlatOp.ask _ w (Instruction.read h) (fun i => (next i,y.1)),y.2.1) :
      FlatOp (Instruction (Fin n) (PairSlot (Fin n) a)) (Fin n) (S × Scratch u) × Reader.Counts) =
    (.ask _ w (.read h') (fun i => (next i,y'.1)),y'.2.1) := by
  subst y'
  rfl

theorem fromWord_eq (q : ClockCommand p a (fun _ => slotCapacity D) T S)
    (d : q.Engine) (hd : q.Priced (Nat.clog 2 (Fintype.card (Fin n))) d)
    (b : q.ModuleAt (Nat.clog 2 D)) (h : q.Installed P (indexLabel (naming n)) b)
    (he : q.Numbered ht ha x b) (m : Scratch (Nat.clog 2 (Fintype.card (Fin n)))) :
    q.fromWord hb d hd b h he m = q.instrument (indexLabel (naming n)) hb d hd b h m := by
  cases q with
  | read z next =>
    change z.Device (Nat.clog 2 D) at b
    change b.Valid P (indexLabel (naming n)) at h
    let R := interpretBus (naming n) (Nat.zero_lt_of_lt s.isLt) ht ha
      (Nat.clog 2 D) b.deck.rig.width x
    change R.face (naming n) = b.deck.face at he
    change z.Engine at d
    change z.Priced _ d at hd
    exact ask_eq_counts (h.busMeasure_eq hd m hb he) (h.bus_pulse hd m hb he)
      (h.query_pulse hd hb (Reader.build_fits _ _ _) m) next
  | _ => rfl

end ClockCommand
end PathPrinting.Forest
