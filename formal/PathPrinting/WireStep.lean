module

public import PathPrinting.WireReading
public import PathPrinting.WireBudget

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.ClockCommand
open scoped GraphFlow
variable {V S : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {a u : ℕ} {c : V → ℕ} {T : Option ℕ}

def extra : (q : ClockCommand p a c T S) → q.Engine → ℕ
  | .read z _, d => (Ripple.total z.wordBits z.stages d.cost).extra
  | _, _ => 0

def Wired (u : ℕ) : (q : ClockCommand p a c T S) → q.Engine → Prop
  | .read (w := w) z _, d =>
    let r := Ripple.total z.wordBits z.stages d.cost
    Fintype.card z.Address ≤ 2^(158*u) ∧ r.turns = w ∧ r.extra ≤ wireRate u
  | _, _ => True

def issue (u : ℕ) : (q : ClockCommand p a c T S) → (d : q.Engine) →
    q.Priced u d → Scratch u → Effect V S a u
  | .halt b w, _, _, _ => (.halt b w,0)
  | .go v w x, _, _, m => (.go v w (x,m),0)
  | .seed next, _, _, m => (.ask _ 0 .seed (fun i => (next i,m)),0)
  | .read (w := w) z next, d, h, m =>
    let hd : z.Priced u d := h
    let y := hd.reading m
    (.ask y.2.2 w (.read (hd.reading_pulse m)) (fun i => (next i,y.1)),y.2.1.extra)

theorem issue_eq (q : ClockCommand p a c T S) (d : q.Engine)
    (h : q.Priced u d) (m : Scratch u) :
    (q.issue u d h m).2 = q.extra d ∧
      ∃ m' : Scratch u, (q.issue u d h m).1 = Flat.relocate (Flat.attach S m') q.erase := by
  cases q with
  | read z next =>
    change z.Engine at d
    change z.Priced u d at h
    refine ⟨congrArg (fun y => y.2.1.extra) (h.reading_eq m),(h.reading m).1,?_⟩
    exact ask_eq (congrArg (fun y => y.2.2) (h.reading_eq m))
      (Instruction.read (A := PairSlot V a) (h.reading_pulse m)) (.read z.pulse)
      (fun i => (next i,(h.reading m).1))
  | _ => exact ⟨rfl,m,rfl⟩

theorem Priced.wired {q : ClockCommand p a c T S} {d : q.Engine}
    (h : q.Priced (Nat.clog 2 (Fintype.card V)) d)
    (ht : T.getD 0 ≤ 8*Fintype.card V) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (hc : ∑ v, c v ≤ 2*(Fintype.card V)^2) :
    q.Wired (Nat.clog 2 (Fintype.card V)) d ∧
      q.extra d ≤ wireRate (Nat.clog 2 (Fintype.card V))*Flat.debit q.erase := by
  cases q with
  | read z =>
    obtain ⟨hw,ht,hb,hr⟩ := z.wire_bounds ht ha hc h
    exact ⟨⟨hw,ht,hb⟩,hr⟩
  | _ => exact ⟨trivial,Nat.zero_le _⟩

end PathPrinting.Forest.ClockCommand
