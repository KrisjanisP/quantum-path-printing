module

public import PathPrinting.PhysicalBond
public import PathPrinting.WireReading

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.ClockReading
open Physical
open scoped GraphFlow
variable {V X : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {a w u r : ℕ} {c : V → ℕ} {T : Option ℕ} {μ : PMF X}
  (z : ClockReading p a c T X μ w)

abbrev Floor (R : Rig z.readout.Slot) :=
  Ripple.Address z.wordBits z.stages (Physical.Pair R.width)

def interpret (R : Rig z.readout.Slot) : z.Floor R → X :=
  padRead (framed z.wordBits z.stages (clean R.code))
    (z.readout.read z.clock) z.readout.null

namespace Priced
variable {z} {d : z.Engine} (h : z.Priced u d)
  {P : Ports G r} {label : V ↪ Word u} {R : Rig z.readout.Slot}
  (hr : z.readout.Correct P label R) (m : Scratch u)

include hr in
theorem physical_fire :
    d.fire h.fits R.step m (Comparison.input z.wordBits z.stages R.boot.seed) =
      padAmplitude (framed z.wordBits z.stages (clean R.code)) (z.readout.state z.clock) := by
  rw [PinProgram.seed_eq hr.prepare,hr.tracks.fire h.1]
  change Ripple.inject _ (z.readout.evolve z.clock (z.readout.initial z.clock)) = _
  rw [z.readout.evolve_initial]
  rfl

include hr in
theorem physical_born :
    BornOn (d.fire h.fits R.step m (Comparison.input z.wordBits z.stages R.boot.seed))
      (z.interpret R) μ := by
  rw [h.physical_fire hr]
  exact z.readout_law.2.1.pad z.readout_law.1 _ _

/-- Evolve the output of the coin-and-bit loader on the two-word bus.
The distribution uses the actual amplitudes on the entire final basis. -/
def physical (hr : z.readout.Correct P label R) (m : Scratch u) :
    Scratch u × Ripple.Bill × PMF X :=
  let t := d.wired h.fits R.step m
  let v := Ripple.flatten (t.2.2
    (Ripple.expand (Comparison.input z.wordBits z.stages R.boot.seed)))
  (t.1,t.2.1,BornOn.observe v (z.interpret R) (h.physical_born hr m).1)

theorem physical_eq :
    h.physical hr m =
      ((d.writes h.fits).run m,Ripple.total z.wordBits z.stages d.cost,μ) := by
  have hc := d.wired_cost h.fits R.step m
  exact Prod.ext hc.1 (Prod.ext hc.2 (h.physical_born hr m).observe_eq)

theorem physical_pulse : Pulse V X (h.physical hr m).2.2 w := by
  rw [h.physical_eq]
  exact z.pulse

end Priced
end PathPrinting.Forest.ClockReading
