module

public import PathPrinting.PulsePacket
public import PathPrinting.ClockReading

@[expose] public section
noncomputable section
namespace PathPrinting
open scoped GraphFlow

variable {V A : Type} [Fintype V] [Fintype A] {E : Type} [Fintype E]

/-- Even without validity, truncated subtraction cannot create extra
spares beyond the two nominal banks. -/
theorem Layout.spare_card_le (G : Flow.Net V E) (pin : A → V) (c : V → ℕ) (h : ℕ) :
    Fintype.card (Layout.Spare G pin c h) ≤ (1+h)*(∑ v, c v) := by
  classical
  simp only [Layout.Spare, Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin]
  calc
    ∑ v, (c v - Layout.inc G v + (h * c v - Layout.pinCount pin v)) ≤
        ∑ v, (c v + h * c v) := by
          apply Finset.sum_le_sum
          intro v _
          exact Nat.add_le_add (Nat.sub_le _ _) (Nat.sub_le _ _)
    _ = (1+h)*(∑ v, c v) := by simp [Finset.sum_add_distrib, Finset.mul_sum, add_mul]

namespace Forest

theorem slot_basis_bits {u h : ℕ} (G : SimpleGraph V) (pin : A → V) (c : V → ℕ)
    (ha : Fintype.card A ≤ 2) (hu : 20 ≤ u) (hv : Fintype.card V ≤ 2^u)
    (hc : ∑ v, c v ≤ 2*(Fintype.card V)^2) (hh : h ≤ 2^(21*u)) :
    Fintype.card (Slots.Idx A G.edgeSet (Layout.Spare (Search.net G) pin c h)) ≤ 2^(27*u) := by
  have he := edge_card_le G
  have hs := Layout.spare_card_le (Search.net G) pin c h
  have hn : (Fintype.card V)^2 ≤ 2^(2*u) := by
    calc
      _ ≤ (2^u)^2 := Nat.pow_le_pow_left hv _
      _ = _ := by rw [← pow_mul]; congr 1; omega
  have hp : 1 ≤ 2^(21*u) := Nat.one_le_pow _ _ (by decide)
  have hq : 1 ≤ 2^(2*u) := Nat.one_le_pow _ _ (by decide)
  have hm : (1+h)*(∑ v, c v) ≤ (1+2^(21*u))*(2*2^(2*u)) :=
    Nat.mul_le_mul (by omega) (hc.trans (Nat.mul_le_mul_left 2 hn))
  have hb : 2+2*(Fintype.card V)^2+(1+h)*(∑ v, c v) ≤
      8*2^(21*u)*2^(2*u) := by nlinarith
  have ht : 8*2^(21*u)*2^(2*u) ≤ 2^(27*u) := by
    calc
      _ = 2^(3+21*u+2*u) := by rw [pow_add, pow_add]; norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Slots.Idx, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  omega

theorem stage_bits {J a u : ℕ} (hu : 20 ≤ u) (hj : J ≤ 2^(31*u))
    (ha : a ≤ 17) :
    Slots.precisionStages J a ≤ 32*u ∧ Slots.precisionBits J a ≤ 33*u := by
  have hp : a+2 ≤ 2^u := by
    have : 2^20 ≤ 2^u := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at this
    omega
  have hmul : J*(a+2) ≤ 2^(32*u) := by
    calc
      _ ≤ 2^(31*u)*2^u := Nat.mul_le_mul hj hp
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hs : Slots.precisionStages J a ≤ 32*u := Nat.clog_le_of_le_pow hmul
  refine ⟨hs, ?_⟩
  simp only [Slots.precisionBits]
  omega

end Forest
end PathPrinting
