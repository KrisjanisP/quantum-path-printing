module

public import PathPrinting.ArborBorn
public import PathPrinting.ArborPulse

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor.Line
open Slots

variable {n a : ℕ} {X : Type} (L : Line n a X)

abbrev width := precisionBits L.clock L.prec
abbrev stages := precisionStages L.clock L.prec

def input (h : L.Ready) : Bits.ClockIn L.width :=
  ⟨L.clock,h.time,(Comparison.precision_grid L.clock L.prec h.time 0).1⟩

def engine (h : L.Ready) : Bits.Driver L.width L.stages :=
  Bits.immediate (L.input h) L.stages

theorem expense (h : L.Ready) : (L.engine h).cost ≤ Bits.price L.width L.stages := by
  rw [engine,Bits.immediate_cost]
  apply le_trans _ (Nat.le_add_left _ _)
  exact Nat.mul_le_mul_left _
    (Nat.le_mul_of_pos_left _ (by unfold Bits.stageDepth; omega))

theorem fits (ha : a+22 ≤ digits n) (h : L.Ready) :
    Bits.width L.width ≤ 67*digits n := by
  have hu : 20 ≤ digits n := by omega
  obtain ⟨hk,hb⟩ := stage_bits hu h.clock h.prec
  have hs : Bits.space L.width ≤ 938*digits n := (Bits.log_cost hu hb hk).1
  unfold Bits.space at hs
  omega

theorem budget (ha : a+22 ≤ digits n) (h : L.Ready) :
    let r := Ripple.total L.width L.stages (L.engine h).cost
    1 ≤ r.turns ∧ r.turns = Schedule.steps L.clock L.prec ∧
      r.extra ≤ wireRate (digits n) ∧ L.width ≤ 33*digits n ∧ L.stages ≤ 32*digits n := by
  intro r
  have hu : 20 ≤ digits n := by omega
  obtain ⟨hk,hb⟩ := stage_bits hu h.clock h.prec
  have hp := (Bits.log_cost hu hb hk).2
  have he := (Ripple.register_bounds hu hb hk (I := Unit)
    (by simpa using Nat.one_le_pow (27*digits n) 2 (by decide)) (L.engine h).cost).2
  have ht : r.turns = Schedule.steps L.clock L.prec := by
    rw [Schedule.steps,Comparison.walk_steps]
    rfl
  refine ⟨?_,ht,?_,hb,hk⟩
  · rw [ht]
    exact Schedule.steps_pos L.prec h.time
  · change (L.engine h).cost + (r.hadamards + r.toggles) ≤ _
    exact Nat.add_le_add ((L.expense h).trans hp) he

end PathPrinting.Forest.Arbor.Line
