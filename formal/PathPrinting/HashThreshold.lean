module

public import PathPrinting.HashNumeral

@[expose] public section

namespace PathPrinting.Hash

theorem high_clear {r k : ℕ} (x : Bits r) (hk : k ≤ r) :
    (numeral r x).val < 2^r / 2^k ↔
      ∀ i : Fin r, r-k ≤ i.val → x i = 0 := by
  rw [Nat.pow_div hk (by decide : 0 < 2)]
  constructor
  · intro h i hi
    have hb : (numeral r x).val.testBit i.val = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hi))
    rw [numeral_testBit] at hb
    simpa using hb
  · intro h
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    by_cases hir : i < r
    · have hb := h ⟨i, hir⟩ hi
      change (numeral r x).val.testBit (⟨i, hir⟩ : Fin r).val = false
      rw [numeral_testBit]
      simp [hb]
    · apply Nat.testBit_lt_two_pow
      exact lt_of_lt_of_le (numeral r x).isLt
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hir))

theorem bucket_bit {r : ℕ} (x : Bits r) (j w i : ℕ) :
    ((numeral r x).val / (2^j * 2^w)).testBit i =
      (numeral r x).val.testBit (j+w+i) := by
  rw [← Nat.pow_add, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]

end PathPrinting.Hash
