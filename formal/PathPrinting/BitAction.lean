module

public import PathPrinting.BitCommon
public import PathPrinting.BitShot
public import PathPrinting.BitThread

@[expose] public section
noncomputable section
namespace PathPrinting

open Slots
open scoped GraphFlow

namespace Bits
variable {b k W : ℕ} {I B : Type} [Fintype I] [Fintype B]

/-- Take the two outputs of one interleaved evaluation: the final
classical bits and the complexification of its action on amplitudes. -/
def Driver.sweep (d : Driver b k) (h : width b ≤ W)
    (U : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) (hu : ∀ v, ‖U v‖ = ‖v‖)
    (m : Duo 7 W) (e : Ancillas b k × I ↪ B) :
    Duo 7 W × (EuclideanSpace ℂ B ≃ₗᵢ[ℂ] EuclideanSpace ℂ B) :=
  let t := d.tape h U m
  let f := (Comparison.amplitudes b k I).conj t.2
  (t.1,complexLift (padMap e f) (padMap_energy e _ (d.wideMap_energy h U hu m)))

end Bits

namespace Forest
variable {V S X : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {a u w n : ℕ} {c : V → ℕ} {T : Option ℕ} {μ : PMF X}

namespace ClockReading.Priced

variable {z : ClockReading p a c T X μ w} {d : z.Engine}
  (h : z.Priced u d) (e : z.readout.Basis z.clock ↪ (Fin n → Bool)) (m : Scratch u)

theorem sweep_measures :
    let L := z.readout
    Measures (d.sweep h.fits L.walk L.walk_norm m e).2 (L.ket z.clock e)
      (padRead e (L.read z.clock) L.null) μ := by
  change Measures (d.wideUnitary h.fits z.readout.walk z.readout.walk_norm m e) _ _ _
  rw [d.wideUnitary_eq h.fits z.readout.walk z.readout.walk_norm m e]
  exact (h.measure _ e).1

def cycle : Scratch u × PMF X :=
  let L := z.readout
  let y := d.sweep h.fits L.walk L.walk_norm m e
  (y.1,shot y.2 (L.ket z.clock e) (h.sweep_measures e m).1
    (padRead e (L.read z.clock) L.null))

theorem cycle_eq : h.cycle e m = ((d.writes h.fits).run m,μ) := by
  apply Prod.ext
  · have he := congrArg Prod.fst (d.tape_eq h.fits z.readout.walk m)
    exact he
  · exact (h.sweep_measures e m).shot_eq

theorem cycle_pulse : Pulse V X (h.cycle e m).2 w := by
  rw [h.cycle_eq]
  exact z.pulse

end ClockReading.Priced

namespace ClockCommand

abbrev Effect (V S : Type) [Fintype V] (a u : ℕ) :=
  FlatOp (Instruction V (PairSlot V a)) V (S × Scratch u) × ℕ

/-- The sampled PMF is built from the evolved amplitudes. Its old
address contract is needed only to justify the read instruction. -/
def perform (u n : ℕ) : (q : ClockCommand p a c T S) → (d : q.Engine) →
    q.Priced u d → q.Encoding n → Scratch u → Effect V S a u
  | .halt b w, _, _, _, _ => (.halt b w,0)
  | .go v w x, _, _, _, m => (.go v w (x,m),0)
  | .seed next, _, _, _, m => (.ask _ 0 .seed (fun i => (next i,m)),0)
  | .read (w := w) z next, d, h, e, m =>
    let hp : z.Priced u d := h
    let y := hp.cycle e m
    (.ask y.2 w (.read (hp.cycle_pulse e m)) (fun i => (next i,y.1)),
      (d.writes hp.fits).length)

omit [Fintype V] in
theorem ask_eq {P : Pricing} {ν : PMF X} (h : ν = μ)
    (a : P X ν w) (b : P X μ w) (f : X → S) :
    (FlatOp.ask ν w a f : FlatOp P V S) = .ask μ w b f := by
  subst ν
  rfl

theorem perform_eq (q : ClockCommand p a c T S) (d : q.Engine)
    (h : q.Priced u d) (e : q.Encoding n) (m : Scratch u) :
    (q.perform u n d h e m).2 = q.fee d ∧
      ∃ m' : Scratch u, (q.perform u n d h e m).1 = Flat.relocate (Flat.attach S m') q.erase := by
  cases q with
  | read z next =>
    change z.Engine at d
    change z.readout.Basis z.clock ↪ (Fin n → Bool) at e
    change z.Priced u d at h
    refine ⟨d.writes_length h.fits,(h.cycle e m).1,?_⟩
    exact ask_eq (congrArg Prod.snd (h.cycle_eq e m))
      (Instruction.read (A := PairSlot V a) (h.cycle_pulse e m)) (.read z.pulse)
      (fun i => (next i,(h.cycle e m).1))
  | _ => exact ⟨rfl,m,rfl⟩

end ClockCommand
end Forest
end PathPrinting
