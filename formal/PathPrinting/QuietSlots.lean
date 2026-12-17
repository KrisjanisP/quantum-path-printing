module

public import PathPrinting.Actuation

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.WalkReadout
open Slots
open scoped GraphFlow
variable {V X : Type} [Fintype V] (L : WalkReadout V X)

def token (i : L.Slot) : Option (Sym2 V) :=
  (edgeTag L.A L.G.edgeSet L.Spares i).map Subtype.val

theorem frozen_token (h : L.Frozen) (J : ℕ) (a : L.Aux J) (i : L.Slot)
    (hn : L.state J a i ≠ 0) : L.token i = none := by
  classical
  cases i with
  | inl i => rfl
  | inr i =>
    cases i with
    | inr i => rfl
    | inl i =>
      have hv : L.pinState (.inr (.inl i)) = 0 := by
        simp [pinState, start]
      let R := fun (x y : EuclideanSpace ℝ L.Slot) => L.walk x = x ∧ x (.inr (.inl i)) = 0
      have he : Comparison.Evolves R L.walk L.walk := {
        zero := by simp [R]
        add := by
          intro x y x' y' hx hx'
          simp only [R] at hx hx' ⊢
          simp [map_add, hx.1, hx'.1, hx.2, hx'.2]
        smul := by
          intro c x y hx
          simp only [R] at hx ⊢
          simp [map_smul, hx.1, hx.2]
        step := by
          intro x y hx
          simp only [R] at hx ⊢
          simpa [hx.1] using hx }
      have hr := he.blank_run (x := L.pinState) (y := L.pinState) (precisionBits J L.prec)
        (precisionStages J L.prec) (1-1/J) ⟨h,hv⟩ a.1 a.2
      apply False.elim
      apply hn
      exact hr.2

def Reports (f : Option (Sym2 V) → X) := ∀ i, f (L.token i) = L.tag i

end PathPrinting.Forest.WalkReadout

namespace PathPrinting.Forest.ClockReading
open Slots
open scoped GraphFlow
variable {V X : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {a w : ℕ} {c : V → ℕ} {T : Option ℕ} {μ : PMF X}

theorem reporter (z : ClockReading p a c T X μ w) : ∃ f, z.readout.Reports f := by
  classical
  cases z with
  | scale i j => exact ⟨fun _ => true, fun _ => rfl⟩
  | root u σ j h => exact ⟨fun _ => true, fun _ => rfl⟩
  | test l i =>
    rcases i with t | ⟨i,⟨E,x,y⟩ | ⟨j,f,x,y⟩⟩ <;>
      exact ⟨fun _ => true, fun _ => rfl⟩
  | label l q i h =>
    rcases i with t | ⟨i,j⟩ <;> exact ⟨fun _ => true, fun _ => rfl⟩
  | @edge _ F A l i =>
    refine ⟨Function.extend (Option.map (Subtype.val : F.edgeSet → Sym2 V)) id (fun _ => none), ?_⟩
    intro j
    have inj : Function.Injective (Option.map (Subtype.val : F.edgeSet → Sym2 V)) := by
      intro x y h
      cases x <;> cases y <;> simp_all [Subtype.ext_iff]
    exact inj.extend_apply id (fun _ => none) _

end PathPrinting.Forest.ClockReading
