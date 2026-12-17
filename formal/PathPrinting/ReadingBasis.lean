module

public import PathPrinting.BasisRoom
public import PathPrinting.ReadoutHeight
public import PathPrinting.BornPad

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open Slots
open scoped GraphFlow
variable {V X : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {p : G.Walk s t}
  {a w u J : ℕ} {c : V → ℕ} {T : Option ℕ} {μ : PMF X}

namespace WalkReadout
variable (L : WalkReadout V X)

theorem basis_card (J : ℕ) :
    Fintype.card (L.Basis J) =
      2^(precisionStages J L.prec + precisionBits J L.prec) * Fintype.card L.Slot := by
  simp only [Basis, Aux, Ancillas, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, pow_add]

theorem basis_bound (hl : L.Small c u) (hu : 20 ≤ u) (hv : Fintype.card V ≤ 2^u)
    (hc : ∑ v, c v ≤ 2*(Fintype.card V)^2) (hj : J ≤ 2^(31*u)) :
    Fintype.card (L.Basis J) ≤ 2^(92*u) := by
  obtain ⟨rfl,ha,hp,hh⟩ := hl
  have hs : Fintype.card L.Slot ≤ 2^(27*u) := slot_basis_bits L.G L.pin L.c ha hu hv hc hh
  obtain ⟨hk,hb⟩ := stage_bits hu hj hp
  rw [basis_card]
  apply (Nat.mul_le_mul_left _ hs).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Every padding to the given register works. The value on unused
basis labels is zero, so their classical readout can default to null. -/
def OnBits (J d : ℕ) (μ : PMF X) (w : ℕ) : Prop :=
  ∃ e : L.Basis J ↪ (Fin d → Bool),
    BornOn (padAmplitude e (L.state J)) (padRead e (L.read J) L.null) μ ∧
      w = 2^(precisionStages J L.prec)-1

theorem Realizes.on_bits {L : WalkReadout V X} {d : ℕ}
    (h : L.Realizes J μ w) (hc : Fintype.card (L.Basis J) ≤ 2^d) :
    L.OnBits J d μ w := by
  have hr : Fintype.card (L.Basis J) ≤ Fintype.card (Fin d → Bool) := by
    simpa [Fintype.card_fun] using hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hr
  exact ⟨e,h.2.1.pad h.1 e L.null,h.price⟩

end WalkReadout

theorem ClockReading.basis (z : ClockReading p (a+5) c T X μ w)
    (ht : T.getD 0 ≤ 8*Fintype.card V) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (hc : ∑ v, c v ≤ 2*(Fintype.card V)^2) :
    let d := 92*Nat.clog 2 (Fintype.card V)
    Fintype.card (z.readout.Basis z.clock) ≤ 2^d ∧
      z.readout.OnBits z.clock d μ w := by
  have h := z.readout.basis_bound (z.small ht ha) (by omega)
    (Nat.le_pow_clog (by decide) _) hc (z.clock_bits ht ha)
  exact ⟨h,z.readout_law.on_bits h⟩

end PathPrinting.Forest
