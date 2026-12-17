module

public import PathPrinting.LiveRead
public import PathPrinting.PhysicalCost
public import PathPrinting.QueryChain

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.ClockReading.Device
open Physical
open scoped GraphFlow
variable {V A X : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {a w u j r l : ℕ} {c : V → ℕ} {T : Option ℕ} {μ : PMF X}
  {z : ClockReading p a c T X μ w} {D : z.Device j}
  {P : Ports G j} {label : V ↪ Word u}
  {B : Adapter V A j r l} {O : A → Word r} {d : z.Engine}
  (hd : z.Priced u d) (h : D.Valid P label) (hb : B.Supplies O P)
  {R : Reader A D.deck.rig.width r l} (hr : R.Fits D.deck.face B s) (m : Scratch u)

/-- Run the fetch once, before the blank test. The two counters are
independent of the measured address, even on failure. -/
def terminal (D : z.Device j) (R : Reader A D.deck.rig.width r l) (O : A → Word r) :
    Reader.Counts × (D.Basis r l → X) :=
  let t := R.decode D.deck.face O
  (t.1,fun y =>
    let aux := (y.2.2.1,y.2.2.2.1.1)
    let ans := t.2 y.2.2.2.2.1.1
    onBlank (Slots.zeroAncillas z.wordBits z.stages) D.post z.readout.null (aux,ans))

include hr in
theorem terminal_eq :
    D.terminal R O = (Reader.readCost D.deck.face l,D.read B O) := by
  refine Prod.ext (hr.costs O).2 ?_
  funext y
  simp only [terminal,read,hr.decode O,onBlank]

include hr in
theorem failed (y : D.Basis r l) (hl : D.deck.face.active = 1)
    (hy : (y.2.2.1,y.2.2.2.1.1) ≠ Slots.zeroAncillas z.wordBits z.stages) :
    (D.terminal R O).1.1 = 2*(l+1) ∧ (D.terminal R O).2 y = z.readout.null := by
  rw [terminal_eq hr]
  simp [Reader.readCost,hl,read,onBlank,hy]

/-- The counters and the two functions defining the Born experiment
come from the same executions of the driver and the terminal script. -/
def experiment (D : z.Device j) (R : Reader A D.deck.rig.width r l)
    (O : A → Word r) (m : Scratch u) :
    Scratch u × Reader.Counts × (D.Basis r l → ℝ) × (D.Basis r l → X) :=
  let t := R.drive D.deck.face O d hd.fits m
  let f := D.terminal R O
  (t.1,t.2.1 + f.1,Ripple.flatten (t.2.2 (Ripple.expand (D.start r l))),f.2)

include hr in
theorem experiment_eq :
    let y := D.experiment hd R O m
    let t := d.wired hd.fits (D.deck.face.step B O s) m
    y.1 = t.1 ∧ y.2.1 = t.2.1.turns • Reader.shiftCost D.deck.face l +
      Reader.readCost D.deck.face l ∧
      y.2.2 = (d.fire hd.fits (D.deck.face.step B O s) m (D.start r l),D.read B O) := by
  obtain ⟨hm,hc,he⟩ := hr.drive O d hd.fits m
  simp only [experiment,terminal_eq hr,hm,hc,he,true_and]
  rfl

include h hb hr in
theorem Valid.signal :
    let y := D.experiment hd R O m
    BornOn y.2.2.1 y.2.2.2 μ := by
  dsimp only
  rw [(experiment_eq hd hr m).2.2]
  exact h.measured hd hb m

def Valid.measureBoth (h : D.Valid P label) (hb : B.Supplies O P)
    (hr : R.Fits D.deck.face B s) (m : Scratch u) : Scratch u × Reader.Counts × PMF X :=
  let y := D.experiment hd R O m
  (y.1,y.2.1,BornOn.observe y.2.2.1 y.2.2.2 (h.signal hd hb hr m).1)

def Valid.query (h : D.Valid P label) (hb : B.Supplies O P)
    (hr : R.Fits D.deck.face B s) (m : Scratch u) : Scratch u × ℕ × PMF X :=
  let y := h.measureBoth hd hb hr m
  (y.1,y.2.1.1,y.2.2)

theorem Valid.query_eq :
    h.query hd hb hr m =
      let y := h.run hd hb m
      (y.1,D.deck.charge .raw l y.2.1,y.2.2) := by
  obtain ⟨hm,hc,_⟩ := experiment_eq hd hr m
  have ho : (h.run hd hb m).2.2 = μ := by rw [h.run_eq hd hb]
  refine Prod.ext hm (Prod.ext ?_ ((h.signal hd hb hr m).observe_eq.trans ho.symm))
  change (D.experiment hd R O m).2.1.1 =
    D.deck.charge .raw l (d.wired hd.fits (D.deck.face.step B O s) m).2.1
  simp [hc,Reader.shiftCost,Reader.readCost,Deck.charge,Tariff.raw]

theorem Valid.query_pulse : Pulse V X (h.query hd hb hr m).2.2 w := by
  rw [h.query_eq]
  exact h.pulse hd hb m

end PathPrinting.Forest.ClockReading.Device
