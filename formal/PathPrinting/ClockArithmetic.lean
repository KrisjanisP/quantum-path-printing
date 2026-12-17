module

public import PathPrinting.IntegerClock

@[expose] public section
namespace PathPrinting.Comparison

def GridFits (b J i : ℕ) : Prop :=
  let B := 2^b
  let x := integerPower b J i
  J ≤ B ∧ x < B ∧ (J-1)*B < 2^(2*b) ∧ x*x < 2^(2*b) ∧
    x*B < 2^(2*b) ∧ B+x < 2^(b+1) ∧ 2*(B+x) ≤ 2^(b+2) ∧
    integerThreshold b J i < B

theorem gridFits (b J : ℕ) (hJ : 2 ≤ J) (hb : J ≤ 2^b) (i : ℕ) :
    GridFits b J i := by
  have hx := integerPower_lt b J hJ i
  have ht := integerThreshold_lt b J i
  have hp : 0 < 2^b := by positivity
  have hj : J - 1 + 1 = J := Nat.sub_add_cancel (by omega)
  have hs : 2^(2*b) = 2^b * 2^b := by
    rw [show 2*b = b+b by omega, pow_add]
  have h1 : 2^(b+1) = 2^b * 2 := by simp [pow_add]
  have h2 : 2^(b+2) = 2^b * 4 := by simp [pow_add]
  dsimp [GridFits]
  rw [hs, h1, h2]
  refine ⟨hb, hx, ?_, ?_, ?_, ?_, ?_, ht⟩ <;> nlinarith

theorem precision_grid (J a : ℕ) (hJ : 2 ≤ J) (i : ℕ) :
    GridFits (Slots.precisionBits J a) J i := by
  apply gridFits _ J hJ _ i
  have hs := (Slots.precisionStages_bounds J a hJ).1
  have hp : 2^(Slots.precisionStages J a) ≤ 2^(Slots.precisionBits J a) :=
    Nat.pow_le_pow_right (by decide) (by simp only [Slots.precisionBits]; omega)
  nlinarith

end PathPrinting.Comparison
