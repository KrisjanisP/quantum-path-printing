module

public import PathPrinting.BitWave
public import PathPrinting.ReadingLayers

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open Slots
open scoped GraphFlow

variable {V X B : Type} [Fintype V] [Fintype B] {G : SimpleGraph V} {s t : V}
  {p : G.Walk s t} {a w u : ℕ} {c : V → ℕ} {T : Option ℕ} {μ : PMF X}

def bitRate (u : ℕ) := 10^10*u^5

namespace ClockReading

variable (z : ClockReading p a c T X μ w)

abbrev wordBits := precisionBits z.clock z.readout.prec
abbrev stages := precisionStages z.clock z.readout.prec
abbrev Engine := Bits.Driver z.wordBits z.stages

def inputClock : Bits.ClockIn z.wordBits :=
  ⟨z.clock,z.charge.1,(Comparison.precision_grid _ z.readout.prec z.charge.1 0).1⟩

def Priced (u : ℕ) (d : z.Engine) :=
  d.Valid z.inputClock ∧ Bits.space z.wordBits ≤ 938*u ∧ d.cost ≤ bitRate u

include z in
theorem invoice_pos : 1 ≤ w := by
  have h := (precisionStages_bounds z.clock z.readout.prec z.charge.1).1
  rw [z.readout_law.price]
  have ht : 2 ≤ z.clock * (z.readout.prec + 2) :=
    z.charge.1.trans (Nat.le_mul_of_pos_right _ (by omega))
  omega

theorem engine (z : ClockReading p (a+5) c T X μ w)
    (ht : T.getD 0 ≤ 8*Fintype.card V) (ha : a+22 ≤ Nat.clog 2 (Fintype.card V)) :
    ∃ d : z.Engine, z.Priced (Nat.clog 2 (Fintype.card V)) d := by
  obtain ⟨hk,hb⟩ := stage_bits (by omega) (z.clock_bits ht ha) (z.small ht ha).2.2.1
  obtain ⟨hs,hp⟩ := Bits.log_cost (by omega) hb hk
  obtain ⟨_,h⟩ := Bits.drivers z.wordBits z.stages
  obtain ⟨d,_,hd⟩ := h z.inputClock
  exact ⟨d,hd,hs,hd.cost_le.trans hp⟩

variable {z} {d : z.Engine}

theorem Priced.fits (h : z.Priced u d) : Bits.width z.wordBits ≤ 67*u := by
  have hs := h.2.1
  unfold Bits.space at hs
  omega

theorem Priced.registers (h : z.Priced u d) :
    Fintype.card (Bits.Memory z.wordBits) ≤ 2^(938*u) := by
  rw [Bits.duo_card]
  exact Nat.pow_le_pow_right (by decide) h.2.1

theorem Priced.cost (h : z.Priced u d) : d.cost ≤ bitRate u * w :=
  h.2.2.trans (Nat.le_mul_of_pos_right _ z.invoice_pos)

/-- Every initial bit pattern gives the same complex unitary, not
just the same probabilities on the designated pin state. -/
theorem Priced.exact (h : z.Priced u d) (m : Bits.Memory z.wordBits)
    (e : z.readout.Basis z.clock ↪ B) :
    d.unitary z.readout.walk z.readout.walk_norm m e = z.readout.unitary z.clock e :=
  h.1.unitary_eq _ z.readout.walk_norm m e

theorem Priced.measure (h : z.Priced u d) (m : Bits.Memory z.wordBits)
    (e : z.readout.Basis z.clock ↪ B) :
    let L := z.readout
    Measures (d.unitary L.walk L.walk_norm m e) (L.ket z.clock e)
        (padRead e (L.read z.clock) L.null) μ ∧ w = 2^z.stages-1 := by
  have hl := z.readout_law
  have hp := hl.2.1.pad hl.1 e z.readout.null
  refine ⟨?_,hl.price⟩
  rw [h.exact]
  exact hp.measures (z.readout.unitary_ket z.clock e)

end ClockReading
end PathPrinting.Forest
