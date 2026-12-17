module

public import PathPrinting.QueryDevice
public import PathPrinting.PhysicalMeter
public import PathPrinting.PairDigits

@[expose] public section
noncomputable section
namespace PathPrinting.Forest
open Physical
open scoped GraphFlow
variable {V S A : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {a u j r l : ℕ} {c : V → ℕ} {T : Option ℕ}
  {P : Ports G j} {label : V ↪ Word u}
  {B : Adapter V A j r l} {O : A → Word r}

namespace ClockCommand

/-- The counters are returned alongside the instruction; neither is
an input to the continuation selected by the measurement. -/
def instrument (label : V ↪ Word u) (hb : B.Supplies O P) :
    (q : ClockCommand p a c T S) → (d : q.Engine) → q.Priced u d →
    (b : q.ModuleAt j) → q.Installed P label b → Scratch u →
      FlatOp (Instruction V (PairSlot V a)) V (S × Scratch u) × Reader.Counts
  | .halt b w, _, _, _, _, _ => (.halt b w,0)
  | .go v w x, _, _, _, _, m => (.go v w (x,m),0)
  | .seed next, _, _, _, _, m =>
    (.ask _ 0 (fairPair_seed V a) (fun i => (next i,m)),0)
  | .read (w := w) z next, d, hd, b, h, m =>
    let h₁ : z.Priced u d := hd
    let h₂ : ClockReading.Device.Valid (z := z) b P label := h
    let hr := Reader.build_fits b.deck.face B s
    let y := h₂.measureBoth h₁ hb hr m
    (.ask y.2.2 w (.read (h₂.query_pulse h₁ hb hr m)) (fun i => (next i,y.1)),y.2.1)

def scripts (label : V ↪ Word u) (hb : B.Supplies O P)
    (q : ClockCommand p a c T S) (d : q.Engine) (hd : q.Priced u d)
    (b : q.ModuleAt j) (h : q.Installed P label b) (m : Scratch u) : Effect V S a u :=
  let y := q.instrument label hb d hd b h m
  (y.1,y.2.1)

private theorem ask_script {X : Type} {w : ℕ} (a : ℕ)
    {y y' : Scratch u × ℕ × PMF X} (he : y = y')
    (h : Pulse V X y.2.2 w) (h' : Pulse V X y'.2.2 w) (next : X → S) :
    ((FlatOp.ask _ w (Instruction.read h) (fun i => (next i,y.1)),y.2.1) : Effect V S a u) =
    (.ask _ w (.read h') (fun i => (next i,y'.1)),y'.2.1) := by
  subst y'
  rfl

theorem scripts_eq (hb : B.Supplies O P)
    (q : ClockCommand p a c T S) (d : q.Engine) (hd : q.Priced u d)
    (b : q.ModuleAt j) (h : q.Installed P label b) (m : Scratch u) :
    q.scripts label hb d hd b h m = q.access .raw label hb d hd b h m := by
  cases q with
  | read z next =>
    change z.Engine at d
    change z.Priced u d at hd
    change z.Device j at b
    change b.Valid P label at h
    have hr := Reader.build_fits b.deck.face B s
    exact ask_script a (h.query_eq hd hb hr m) (h.query_pulse hd hb hr m)
      (h.pulse hd hb m) next
  | seed next =>
    exact Prod.ext (ask_eq (fairPair_eq _ a) (fairPair_seed V a)
      .seed (fun i => (next i,m))) rfl
  | _ => rfl

end ClockCommand

namespace ClockProgram.Fitted
variable {C : ClockProgram p a c} {U : C.Engines} {E : C.Devices j}
  {lab : V ↪ Word (Nat.clog 2 (Fintype.card V))}
  (h : C.Fitted P lab E) (hd : C.Priced U) (hb : B.Supplies O P)

def issueBoth (y : Work V a) :=
  (C.code y.1).instrument lab hb (U y.1) (hd y.1) (E y.1) (h y.1) y.2

def execute (y : Work V a) :=
  let z := h.issueBoth hd hb y
  (z.1,z.2.1)

def oracle : Flat (Instruction V (PairSlot V a)) V (Work V a) :=
  fun y => (h.execute hd hb y).1

def calls (y : Work V a) := (h.execute hd hb y).2

def counts (y : Work V a) := (h.issueBoth hd hb y).2

theorem oracle_eq : h.oracle hd hb = h.step hd hb := by
  funext y
  exact congrArg Prod.fst ((C.code y.1).scripts_eq hb _ (hd y.1) _ (h y.1) y.2)

theorem calls_eq : h.calls hd hb = h.bill hd hb .raw := by
  funext y
  exact congrArg Prod.snd ((C.code y.1).scripts_eq hb _ (hd y.1) _ (h y.1) y.2)

theorem query_threads :
    Flat.Threads C.machine.next (C.charge U E .raw l) (h.oracle hd hb) (h.calls hd hb) := by
  rw [h.oracle_eq,h.calls_eq]
  exact h.threads hd hb _

end ClockProgram.Fitted
end PathPrinting.Forest
