module

public import PathPrinting.PhysicalWalk
public import PathPrinting.PinReading
public import PathPrinting.ClockLayout

@[expose] public section
noncomputable section
namespace PathPrinting
open Physical

namespace Physical
variable {I : Type} [Fintype I] {d : ℕ}

def PinProgram.seed (b : PinProgram d) : State d :=
  WithLp.toLp 2 (fun z => if z.2 = zero d then b.run (false,z.1) else 0)

/-- Reading only the false slice loses no amplitude: the loader
already returned the coin to false. The second address starts blank. -/
theorem PinProgram.seed_eq {b : PinProgram d} {e : I ↪ Word d}
    {v : EuclideanSpace ℝ I}
    (h : b.run = Ripple.inject (parked e) v.ofLp) :
    b.seed = place (clean e) v := by
  ext z
  change (if z.2 = zero d then b.run (false,z.1) else 0) =
    Ripple.inject (clean e) v.ofLp z
  rw [h]
  by_cases hz : ∃ i, clean e i = z
  · obtain ⟨i,rfl⟩ := hz
    rw [Ripple.inject_apply]
    exact (ite_eq_left (show (clean e i).2 = zero d from rfl)).trans
      (Ripple.inject_apply (parked e) v.ofLp i)
  rw [Ripple.inject_outside _ _ _ hz]
  split
  · rename_i h₂
    apply Ripple.inject_outside
    rintro ⟨i,hi⟩
    exact hz ⟨i,Prod.ext (congrArg Prod.snd hi) h₂.symm⟩
  · rfl

structure Rig (I : Type) where
  width : ℕ
  code : I ↪ Word width
  boot : PinProgram width
  step : State width →L[ℝ] State width

end Physical

namespace Forest.WalkReadout
open scoped GraphFlow
variable {V X : Type} [Fintype V] {G : SimpleGraph V} {u p : ℕ}
  (L : WalkReadout V X)

/-- Live devices use the vertex/branch/index bus, not an arbitrary
numbering of the logical basis. The alternative is an identity pulse
only when the logical step fixes the prescribed input. -/
def Assembled (P : Ports G p) (label : V ↪ Word u) (R : Rig L.Slot) :=
  (∃ (q : ℕ) (e : Wiring L.layout p q) (b : PinProgram (u+1+(p+q))),
    L.h = 2^q ∧ L.G ≤ G ∧ P.Fits e ∧
      L.layout.Valid (fun _ => (2:ℝ)^p) (2^q) ∧
      R = ⟨_,e.address (bus label p q),b,P.walk L.G L.target L.pin (bus label p q)⟩) ∨
  (L.Frozen ∧ R.step = 1)

structure Correct (P : Ports G p) (label : V ↪ Word u) (R : Rig L.Slot) : Prop where
  assembled : L.Assembled P label R
  width : R.width ≤ 27*u
  prepare : R.boot.run = Ripple.inject (parked R.code) L.pinState.ofLp
  norm : ∀ x, ‖R.step x‖ = ‖x‖
  tracks : Tracks (clean R.code) L.walk R.step L.pinState

end Forest.WalkReadout
end PathPrinting
