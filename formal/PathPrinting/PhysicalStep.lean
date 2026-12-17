module

public import PathPrinting.PhysicalTable
public import PathPrinting.WireStep

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.ClockCommand
open Physical
open scoped GraphFlow
variable {V S A : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {a u j r l : ℕ} {c : V → ℕ} {T : Option ℕ}
  {P : Ports G j} {label : V ↪ Word u}
  {B : Adapter V A j r l} {O : A → Word r}

/-- Execute the chosen device. Both the surcharge and the successor
scratch come from the same run as the measured reply. -/
def access (Q : Tariff) (label : V ↪ Word u) (hb : B.Supplies O P) :
    (q : ClockCommand p a c T S) → (d : q.Engine) → q.Priced u d →
    (b : q.ModuleAt j) → q.Installed P label b → Scratch u → Effect V S a u
  | .halt b w, _, _, _, _, _ => (.halt b w,0)
  | .go v w x, _, _, _, _, m => (.go v w (x,m),0)
  | .seed next, _, _, _, _, m => (.ask _ 0 .seed (fun i => (next i,m)),0)
  | .read (w := w) z next, d, hd, b, h, m =>
    let h₁ : z.Priced u d := hd
    let h₂ : ClockReading.Device.Valid (z := z) b P label := h
    let y := h₂.run h₁ hb m
    (.ask y.2.2 w (.read (h₂.pulse h₁ hb m)) (fun i => (next i,y.1)),
      b.deck.charge Q l y.2.1)

private theorem ask_tape {X : Type} {w : ℕ} (a : ℕ)
    {y y' : Scratch u × Ripple.Bill × PMF X} (he : y = y')
    (h : Pulse V X y.2.2 w) (h' : Pulse V X y'.2.2 w) (next : X → S) :
    (FlatOp.ask (V := V) _ w (Instruction.read (A := PairSlot V a) h)
      (fun i => (next i,y.1))) =
    (FlatOp.ask _ w (Instruction.read (A := PairSlot V a) h')
      (fun i => (next i,y'.1))) := by
  subst y'
  rfl

theorem access_eq (Q : Tariff) (hb : B.Supplies O P)
    (q : ClockCommand p a c T S) (d : q.Engine) (hd : q.Priced u d)
    (b : q.ModuleAt j) (h : q.Installed P label b) (m : Scratch u) :
    (q.access Q label hb d hd b h m).2 = q.tariff j Q l d b ∧
      (q.access Q label hb d hd b h m).1 = (q.issue u d hd m).1 := by
  cases q with
  | @read X μ w z next =>
    change z.Engine at d
    change z.Priced u d at hd
    change z.Device j at b
    change b.Valid P label at h
    have he := (h.run_eq hd hb m).trans (hd.reading_eq m).symm
    constructor
    · change b.deck.charge Q l (h.run hd hb m).2.1 =
        b.deck.charge Q l (Ripple.total z.wordBits z.stages d.cost)
      rw [h.run_eq hd hb]
    · exact ask_tape a he (h.pulse hd hb m) (hd.reading_pulse m) next
  | _ => exact ⟨rfl,rfl⟩

end PathPrinting.Forest.ClockCommand
