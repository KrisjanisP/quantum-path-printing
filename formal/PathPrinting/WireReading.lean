module

public import PathPrinting.WireAmplitude
public import PathPrinting.BitAction

@[expose] public section
noncomputable section
namespace PathPrinting

namespace BornOn
variable {B X : Type} [Fintype B] {μ : PMF X} {v : B → ℝ} {r : B → X}

def observe (v : B → ℝ) (r : B → X) (hv : (∑ i, (v i)^2) = 1) : PMF X :=
  (PMF.ofFintype (fun i => ENNReal.ofReal ((v i)^2)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg (v i)),hv]
    simp)).map r

theorem observe_eq (h : BornOn v r μ) : observe v r h.1 = μ := by
  have hm : Measures (LinearIsometryEquiv.refl ℂ _) (realKet v) r μ := h.measures rfl
  refine Eq.trans ?_ hm.shot_eq
  unfold observe shot
  congr 1
  ext i
  simp [realKet_sq]

end BornOn

namespace Forest.ClockReading
open scoped GraphFlow
variable {V X : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {a w u : ℕ} {c : V → ℕ} {T : Option ℕ} {μ : PMF X}
  (z : ClockReading p a c T X μ w)

abbrev Address := Ripple.Address z.wordBits z.stages z.readout.Slot

def decode := padRead (Ripple.embed z.wordBits z.stages z.readout.Slot)
  (z.readout.read z.clock) z.readout.null

namespace Priced
variable {z} {d : z.Engine} (h : z.Priced u d) (m : Scratch u)

theorem fire :
    BornOn (d.fire h.fits z.readout.walk m (z.readout.initial z.clock)) z.decode μ := by
  rw [h.1.fire_eq]
  change BornOn (Ripple.inject _ (z.readout.evolve z.clock (z.readout.initial z.clock))) _ _
  rw [z.readout.evolve_initial]
  exact z.readout_law.2.1.pad z.readout_law.1 _ _

/-- Take the PMF from the squared amplitudes on the full wire basis,
alongside the new classical storage and the instruction counters. -/
def reading : Scratch u × Ripple.Bill × PMF X :=
  let t := d.wired h.fits z.readout.walk m
  let v := Ripple.flatten (t.2.2 (Ripple.expand (z.readout.initial z.clock)))
  (t.1,t.2.1,BornOn.observe v z.decode (h.fire m).1)

theorem reading_eq :
    h.reading m =
      ((d.writes h.fits).run m,Ripple.total z.wordBits z.stages d.cost,μ) := by
  have hc := d.wired_cost h.fits z.readout.walk m
  exact Prod.ext hc.1 (Prod.ext hc.2 (h.fire m).observe_eq)

theorem reading_pulse : Pulse V X (h.reading m).2.2 w := by
  rw [h.reading_eq]
  exact z.pulse

end Priced
end Forest.ClockReading
end PathPrinting
