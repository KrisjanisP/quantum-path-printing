module

public import PathPrinting.BitReading
public import PathPrinting.WireCost

@[expose] public section
noncomputable section

namespace PathPrinting.Ripple

def Bill.extra (r : Bill) := r.writes + (r.hadamards + r.toggles)

end PathPrinting.Ripple

namespace PathPrinting.Forest

open Slots
open scoped GraphFlow

variable {V X : Type} [Fintype V] {G : SimpleGraph V} {s t : V}
  {p : G.Walk s t} {a w : ℕ} {c : V → ℕ} {T : Option ℕ} {μ : PMF X}

def wireRate (u : ℕ) := bitRate u + 8500*u^2

theorem ClockReading.wire_bounds (z : ClockReading p (a+5) c T X μ w)
    (ht : T.getD 0 ≤ 8*Fintype.card V) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V))
    (hc : ∑ v, c v ≤ 2*(Fintype.card V)^2)
    {d : z.Engine} (hd : z.Priced (Nat.clog 2 (Fintype.card V)) d) :
    let u := Nat.clog 2 (Fintype.card V)
    let r := Ripple.total z.wordBits z.stages d.cost
    Fintype.card (Ripple.Address z.wordBits z.stages z.readout.Slot) ≤ 2^(158*u) ∧
      r.turns = w ∧ r.extra ≤ wireRate u ∧ r.extra ≤ wireRate u * w := by
  have hu : 20 ≤ Nat.clog 2 (Fintype.card V) := by omega
  obtain ⟨hk,hb⟩ := stage_bits hu (z.clock_bits ht ha) (z.small ht ha).2.2.1
  have hs : Fintype.card z.readout.Slot ≤ 2^(27*Nat.clog 2 (Fintype.card V)) := by
    obtain ⟨h,ha',_,hh⟩ := z.small ht ha
    rw [← h] at hc
    exact slot_basis_bits z.readout.G z.readout.pin z.readout.c ha' hu
      (Nat.le_pow_clog (by decide) _) hc hh
  obtain ⟨hr,he⟩ := Ripple.register_bounds hu hb hk hs d.cost
  have hp : (Ripple.total z.wordBits z.stages d.cost).extra ≤
      wireRate (Nat.clog 2 (Fintype.card V)) := by
    change d.cost + ((Ripple.total z.wordBits z.stages d.cost).hadamards +
      (Ripple.total z.wordBits z.stages d.cost).toggles) ≤ _
    exact Nat.add_le_add hd.2.2 he
  exact ⟨hr, by simpa [Ripple.total] using z.readout_law.price.symm,
    hp, hp.trans (Nat.le_mul_of_pos_right _ z.invoice_pos)⟩

end PathPrinting.Forest
