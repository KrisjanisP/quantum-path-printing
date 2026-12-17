module

public import PathPrinting.OffsetDevice
public import PathPrinting.BitLog
public import PathPrinting.WireCost

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Beam
open Slots Schedule Physical

theorem stages_cap {J a N : ℕ} (hs : steps J a < 2^(830*N)) :
    precisionStages J a ≤ 830*N := by
  by_contra! h
  have hp : 2^(830*N+1) ≤ 2^(precisionStages J a) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hb : 0 < 2^(830*N) := by positivity
  rw [steps,Comparison.walk_steps] at hs
  rw [pow_succ] at hp
  omega

theorem precision_cap {J a N : ℕ}
    (hs : steps J a < 2^(830*N)) (ha : a ≤ 128*N) :
    precisionStages J a ≤ 830*N ∧ precisionBits J a ≤ 958*N+3 := by
  have hk := stages_cap hs
  exact ⟨hk, by unfold precisionBits; omega⟩

theorem tape_card (J a : ℕ) :
    Fintype.card (Tape J a) = 2^(Bits.space (precisionBits J a)) :=
  Bits.duo_card _ _

theorem floor_card (J a d r l : ℕ) :
    Fintype.card (Floor J a d r l) =
      2^(Ripple.bits (precisionBits J a) (precisionStages J a)) * Fintype.card (Bay d r l) :=
  Ripple.address_card _ _ _

/-- Space and local arithmetic costs of the wired sweep. The walk steps and
the port script costs are counted separately. -/
theorem device_cap {V A : Type} {p q d r l J a N : ℕ} (hN : 1 ≤ N)
    (hs : steps J a < 2^(830*N)) (ha : a ≤ 128*N) (hj : 2 ≤ J)
    (hBay : Fintype.card (Bay d r l) ≤ 2^(27*(30*N)))
    (hp : 2 ≤ 2^p) (enc : V × Loc p q ↪ Word d) (x y : V)
    (retain : V → V → Bool) (B : Adapter V A p r l) (O : A → Word r) (m : Tape J a) :
    let bill := ((engine hj a).val.wired le_rfl ((head hp enc x y retain).step B O x) m).2.1
    Fintype.card (Tape J a) ≤ 2^(938*(30*N)) ∧
      Fintype.card (Floor J a d r l) ≤ 2^(158*(30*N)) ∧
      bill.writes ≤ 10^10*(30*N)^5 ∧
      bill.hadamards + bill.toggles ≤ 8500*(30*N)^2 := by
  obtain ⟨hk,hb⟩ := precision_cap hs ha
  have hu : 20 ≤ 30*N := by omega
  have hb' : precisionBits J a ≤ 33*(30*N) := by omega
  have hk' : precisionStages J a ≤ 32*(30*N) := by omega
  obtain ⟨ht,hc⟩ := Bits.log_cost hu hb' hk'
  let z := (engine hj a).val
  obtain ⟨hf,hg⟩ := Ripple.register_bounds hu hb' hk' hBay z.cost
  dsimp only
  rw [(z.wired_cost le_rfl ((head hp enc x y retain).step B O x) m).2]
  refine ⟨?_,hf,?_,hg⟩
  · rw [tape_card]
    exact Nat.pow_le_pow_right (by decide) ht
  · exact (engine hj a).property.cost_le.trans hc

end PathPrinting.Electrical.Beam
