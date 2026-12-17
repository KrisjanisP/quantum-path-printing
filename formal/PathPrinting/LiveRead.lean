module

public import PathPrinting.PhysicalOutput

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.ClockReading
open Physical
open scoped GraphFlow
variable {V A X : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {a w u j r l : ℕ} {c : V → ℕ} {T : Option ℕ} {μ : PMF X}
  {z : ClockReading p a c T X μ w}

theorem device {D : ℕ} (z : ClockReading p (a+5) (fun _ => slotCapacity D) T X μ w)
    (P : Ports G (Nat.clog 2 D)) (label : V ↪ Word (Nat.clog 2 (Fintype.card V)))
    (hne : s ≠ t) (hd : 0 < D) (hD : D ≤ Fintype.card V) (hp : ∀ v, ports G v ≤ D)
    (ht : T.getD 0 ≤ 8*Fintype.card V) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    ∃ b : z.Device (Nat.clog 2 D), b.Valid P label := by
  obtain ⟨R,hR⟩ := z.assemble P label hne hd hD hp ht ha
  obtain ⟨D,rfl,hD',hm⟩ := hR.install _ _ (z.keeps (by omega)) z.target_eq
  obtain ⟨f,hf⟩ := z.reporter
  exact ⟨⟨D,f⟩,hR,hD',hf,hm⟩

namespace Device
variable {P : Ports G j} {label : V ↪ Word u}
  {B : Adapter V A j r l} {O : A → Word r} {D : z.Device j}
  {d : z.Engine} (hd : z.Priced u d) (h : D.Valid P label) (hb : B.Supplies O P)
  (m : Scratch u)

def start (D : z.Device j) (r l : ℕ) :=
  Comparison.input z.wordBits z.stages
    (place (ready D.deck.rig.width r l) D.deck.rig.boot.seed)

include h hb in
theorem Valid.fire :
    d.fire hd.fits (D.deck.face.step B O s) m (D.start r l) =
      padAmplitude (D.image r l) (z.readout.state z.clock) := by
  have tr : Tracks (ready D.deck.rig.width r l) D.deck.rig.step
      (D.deck.face.step B O s) D.deck.rig.boot.seed := Or.inl (h.face.step hb s)
  rw [start,tr.fire hd.1,PinProgram.seed_eq h.rig.prepare,h.rig.tracks.register,
    Ripple.inject_trans]
  change Ripple.inject _ (z.readout.evolve z.clock (z.readout.initial z.clock)) = _
  rw [z.readout.evolve_initial]
  rfl

include h hb in
theorem Valid.measured :
    BornOn (d.fire hd.fits (D.deck.face.step B O s) m (D.start r l)) (D.read B O) μ := by
  rw [h.fire hd hb]
  exact h.born hb

/-- The two raw answer banks participate in the actual comparison
evolution. The measurement reads the entire register without postselection. -/
def Valid.run (h : D.Valid P label) (hb : B.Supplies O P) (m : Scratch u) :
    Scratch u × Ripple.Bill × PMF X :=
  let t := d.wired hd.fits (D.deck.face.step B O s) m
  let v := Ripple.flatten (t.2.2 (Ripple.expand (D.start r l)))
  (t.1,t.2.1,BornOn.observe v (D.read B O) (h.measured hd hb m).1)

theorem Valid.run_eq :
    h.run hd hb m = ((d.writes hd.fits).run m,Ripple.total z.wordBits z.stages d.cost,μ) := by
  have hc := d.wired_cost hd.fits (D.deck.face.step B O s) m
  exact Prod.ext hc.1 (Prod.ext hc.2 (h.measured hd hb m).observe_eq)

theorem Valid.pulse : Pulse V X (h.run hd hb m).2.2 w := by
  rw [h.run_eq hd hb]
  exact z.pulse

end Device
end PathPrinting.Forest.ClockReading
