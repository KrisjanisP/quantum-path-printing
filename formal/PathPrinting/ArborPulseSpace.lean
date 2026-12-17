module

public import PathPrinting.ArborPulseFlow
public import PathPrinting.ArborDrive

@[expose] public section
namespace PathPrinting.Bits.immediate

/-- A full product of two words of the same width fits in twice that width. -/
theorem full_product_lt {w : ℕ} (x y : BitVec w) :
    x.toNat * y.toNat < 2^(2*w) := by
  rw [two_mul, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le x.isLt y.isLt.le (by positivity)

end PathPrinting.Bits.immediate

namespace PathPrinting.Forest.Arbor.Line
open Slots

variable {n a : ℕ} {X : Type} (L : Line n a X)

private theorem pulse_stages (ha : a+22 ≤ digits n) (h : L.Ready) :
    L.stages ≤ 32*digits n :=
  (stage_bits (by omega : 20 ≤ digits n) h.clock h.prec).1

private theorem pulse_cursor_width (ha : a+22 ≤ digits n) (h : L.Ready) :
    2*(L.stages+1)+Bits.width L.width ≤ 134*digits n := by
  have hk := L.pulse_stages ha h
  have hw := L.fits ha h
  omega

theorem pulse_cursor_card (ha : a+22 ≤ digits n) (h : L.Ready) :
    Fintype.card (Bits.immediate.Cursor L.width L.stages) ≤ 2^(134*digits n) :=
  (Bits.immediate.cursor_card L.width L.stages).trans
    (Nat.pow_le_pow_right (by decide) (L.pulse_cursor_width ha h))

/-- Fuel for the rolling threshold generator, measured in word steps. -/
theorem pulse_fuel (ha : a+22 ≤ digits n) (h : L.Ready) :
    L.stages*(L.stages+1) ≤ 1100*(digits n)^2 := by
  have hk := L.pulse_stages ha h
  calc
    _ ≤ (32*digits n)*(33*digits n) := Nat.mul_le_mul hk (by omega)
    _ = 1056*(digits n)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

/-- Budget the rolling cursor and one full product, with no list of powers. -/
theorem pulse_product_width (ha : a+22 ≤ digits n) (h : L.Ready) :
    (2*(L.stages+1)+Bits.width L.width) + 2*Bits.width L.width ≤
      268*digits n := by
  have hc := L.pulse_cursor_width ha h
  have hw := L.fits ha h
  omega

/-- `Fin (2^(2*w))` holds the full product alongside the cursor. -/
theorem pulse_product_card (ha : a+22 ≤ digits n) (h : L.Ready) :
    Fintype.card (Bits.immediate.Cursor L.width L.stages ×
      Fin (2^(2*Bits.width L.width))) ≤ 2^(268*digits n) := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  calc
    _ ≤ 2^(2*(L.stages+1)+Bits.width L.width) * 2^(2*Bits.width L.width) :=
      Nat.mul_le_mul_right _ (Bits.immediate.cursor_card L.width L.stages)
    _ ≤ _ := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (L.pulse_product_width ha h)

end PathPrinting.Forest.Arbor.Line
