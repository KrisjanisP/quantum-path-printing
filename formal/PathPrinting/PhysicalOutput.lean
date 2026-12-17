module

public import PathPrinting.RawWalk
public import PathPrinting.PhysicalReading
public import PathPrinting.AddressScene

@[expose] public section
noncomputable section
namespace PathPrinting
open Physical

theorem Born.pad_supported {C I B X : Type} [Fintype C] [Fintype I] [Fintype B]
    {v : C → EuclideanSpace ℝ I} {r : C × I → X} {μ : PMF X}
    (h : Born v r μ) (hv : (∑ j, ‖v j‖^2) = 1)
    (e : C × I ↪ B) (read : B → X) (null : X)
    (hr : ∀ i, v i.1 i.2 ≠ 0 → read (e i) = r i) :
    BornOn (padAmplitude e v) read μ := by
  classical
  have hp := h.pad hv e null
  refine ⟨hp.1,fun x => (hp.2 x).trans ?_⟩
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : ∃ i, e i = y
  · obtain ⟨i,rfl⟩ := hy
    rw [padAmplitude_apply]
    by_cases hz : v i.1 i.2 = 0
    · simp [hz]
    · rw [hr i hz,show padRead e r null (e i) = r i from e.injective.extend_apply _ _ _]
  · simp [padAmplitude_off e v y hy]

namespace Forest.ClockReading
open scoped GraphFlow
variable {V A X : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {a w u j r l : ℕ} {c : V → ℕ} {T : Option ℕ} {μ : PMF X}
  (z : ClockReading p a c T X μ w)

structure Device (j : ℕ) where
  deck : Deck V z.readout.Slot j
  post : Option (Sym2 V) → X

namespace Device
variable {z} (D : z.Device j)

abbrev Basis (r l : ℕ) := Ripple.Address z.wordBits z.stages (Bay D.deck.rig.width r l)

structure Valid (P : Ports G j) (label : V ↪ Word u) : Prop where
  rig : z.readout.Correct P label D.deck.rig
  face : z.readout.Installed P label D.deck
  post : z.readout.Reports D.post
  masks : D.deck.face.Uses z.edges.keep (z.target.test c)

def image (r l : ℕ) : z.readout.Basis z.clock ↪ D.Basis r l :=
  framed z.wordBits z.stages (D.deck.slot r l)

/-- Measure the flag and comparison bits. On success use just the
address word and one final batch. No inverse of the slot numbering occurs. -/
def read (B : Adapter V A j r l) (O : A → Word r) (y : D.Basis r l) : X :=
  let aux := (y.2.2.1,y.2.2.2.1.1)
  let x := y.2.2.2.2.1.1
  onBlank (Slots.zeroAncillas z.wordBits z.stages)
    (fun x => D.post (D.deck.face.emit B O s x)) z.readout.null (aux,x)

variable {D} {P : Ports G j} {label : V ↪ Word u}
  {B : Adapter V A j r l} {O : A → Word r} (h : D.Valid P label) (hb : B.Supplies O P)

include h hb in
theorem Valid.read (i : z.readout.Basis z.clock)
    (hn : z.readout.state z.clock i.1 i.2 ≠ 0) :
    D.read B O (D.image r l i) = z.readout.read z.clock i := by
  classical
  change onBlank (Slots.zeroAncillas z.wordBits z.stages)
    (fun x => D.post (D.deck.face.emit B O s x)) z.readout.null (i.1,D.deck.rig.code i.2) = _
  simp only [onBlank]
  rw [h.face.emit hb s z.clock _ _ hn,h.post i.2]
  by_cases hi : i.1 = Slots.zeroAncillas z.wordBits z.stages <;>
    simp only [WalkReadout.read,onBlank,hi,↓reduceIte]

include h hb in
theorem Valid.born :
    BornOn (padAmplitude (D.image r l) (z.readout.state z.clock)) (D.read B O) μ :=
  z.readout_law.2.1.pad_supported z.readout_law.1 _ _ z.readout.null (h.read hb)

end Device
end Forest.ClockReading
end PathPrinting
