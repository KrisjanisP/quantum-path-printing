module

public import PathPrinting.Coincident
public import PathPrinting.ReadoutShape
public import PathPrinting.UnitaryReadout

@[expose] public section
noncomputable section
namespace PathPrinting.Forest
open Slots
open scoped GraphFlow

variable {V X : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {a w : ℕ} {c : V → ℕ} {T : Option ℕ} {μ : PMF X}

def WalkReadout.pinState (L : WalkReadout V X) : EuclideanSpace ℝ L.Slot :=
  start L.G.edgeSet L.Spares L.α L.s

def WalkReadout.Frozen (L : WalkReadout V X) := L.walk L.pinState = L.pinState

omit [Fintype V] in
private theorem pair_injective {x y : V} (hne : x ≠ y) :
    Function.Injective (fun b : Bool => if b then x else y) := by
  intro i j
  cases i <;> cases j <;> simp [hne,hne.symm]

private theorem negative_pair (F : SimpleGraph V) (x y : V) (c : V → ℕ) (h : ℕ) :
    let L := WalkReadout.pair F x y c h (-1) 17
    Function.Injective L.pin ∨ L.Frozen := by
  intro L
  by_cases he : x = y
  · exact Or.inr (L.layout.coincident_fixed h Slots.scale ∅ he)
  · exact Or.inl (pair_injective he)

theorem ClockReading.pins (z : ClockReading p a c T X μ w) (hne : s ≠ t) :
    Function.Injective z.readout.pin ∨ z.readout.Frozen := by
  cases z with
  | scale i j => exact Or.inl (pair_injective hne)
  | root u σ j _ => exact Or.inl (pair_injective hne)
  | @test _ F A l i =>
    rcases i with t | ⟨i,⟨E,x,y⟩ | ⟨j,f,x,y⟩⟩
    · exact Or.inl (Function.injective_of_subsingleton (fun _ : Unit => A.root))
    · exact Or.inl (Function.injective_of_subsingleton (fun _ : Unit => x))
    · exact negative_pair F x y A.c (A.size j f)
  | @label _ F A l q i _ =>
    rcases i with t | ⟨i,j⟩
    · exact Or.inl (Function.injective_of_subsingleton (fun _ : Unit => A.root))
    · exact Or.inl (Function.injective_of_subsingleton (fun _ : Unit => q.pin))
  | @edge _ F A l i =>
    rcases i with ⟨i,j,x,y⟩
    rcases negative_pair F x y A.c (2^j.val) with hin | hf
    · exact Or.inl hin
    · exact Or.inr hf

theorem ClockReading.valid_of_pin (z : ClockReading p a c T X μ w)
    (hi : Function.Injective z.readout.pin) (hc : ∀ v, 1 ≤ c v)
    (hp : ∀ v, ports G v ≤ c v) :
    z.readout.layout.Valid (fun v => (c v : ℝ)) z.readout.h := by
  obtain ⟨hg,he,_,q,hq⟩ := z.shape
  rw [← he] at hc hp
  have hv : z.readout.layout.Valid (fun v => (z.readout.c v : ℝ)) z.readout.h :=
    Layout.layout_valid _ _ _ _
      (fun v => (inc_le_ports hg _ (Search.net_ok z.readout.G) v).trans (hp v))
      (Layout.pinCount_le_of_injective _ _ _ hi hc (by rw [hq]; exact one_le_pow₀ (by decide)))
  simpa only [he] using hv

/-- No assumption that the last query was correct. A colliding
antisymmetric pair can instead use the identity on the prepared state. -/
theorem ClockReading.layout_or_fixed (z : ClockReading p a c T X μ w)
    (hne : s ≠ t) (hc : ∀ v, 1 ≤ c v) (hp : ∀ v, ports G v ≤ c v) :
    z.readout.layout.Valid (fun v => (c v : ℝ)) z.readout.h ∨ z.readout.Frozen :=
  (z.pins hne).imp_left fun hi => z.valid_of_pin hi hc hp

end PathPrinting.Forest
