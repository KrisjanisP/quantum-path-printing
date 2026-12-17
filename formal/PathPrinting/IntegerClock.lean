module

public import PathPrinting.Precision
public import Mathlib.Algebra.Order.Floor.Semifield

@[expose] public section
namespace PathPrinting.Comparison

/-- Fixed grid throughout a reading. The retained integer is the numerator
of the rounded approximation to (1-1/J)^(2^i). -/
def integerPower (b J : ℕ) : ℕ → ℕ
  | 0 => ((J-1)*2^b)/J
  | i+1 => (integerPower b J i)^2 / 2^b

def integerThreshold (b J i : ℕ) := integerPower b J i * 2^b / (2^b+integerPower b J i)

theorem integerPower_eq (b J : ℕ) (hJ : 2 ≤ J) (i : ℕ) :
    Geometric.clockPower b (1-1/(J:ℝ)) i = (integerPower b J i : ℝ) / 2^b := by
  have hj : (J:ℝ) ≠ 0 := by exact_mod_cast (show J ≠ 0 by omega)
  have hp : (2:ℝ)^b ≠ 0 := by positivity
  induction i with
  | zero =>
    simp only [Geometric.clockPower, Geometric.roundDown, integerPower]
    have he : (1 - 1 / (J:ℝ)) * (2:ℝ)^b =
        (((J-1)*2^b : ℕ) : ℝ) / J := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ J)]
      simp only [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
      field_simp
    rw [he, Nat.floor_div_eq_div]
  | succ i ih =>
    simp only [Geometric.clockPower, Geometric.roundDown, integerPower]
    rw [ih]
    have he : (((integerPower b J i : ℝ) / 2^b)^2) * 2^b =
        (((integerPower b J i)^2 : ℕ) : ℝ) / ((2^b : ℕ) : ℝ) := by
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      field_simp
    rw [he, Nat.floor_div_eq_div]

theorem integerThreshold_eq (b J : ℕ) (hJ : 2 ≤ J) (i : ℕ) :
    integerThreshold b J i = dyadicNumerator b (1-1/(J:ℝ)) i := by
  unfold integerThreshold dyadicNumerator
  rw [integerPower_eq b J hJ i]
  have hp : (2:ℝ)^b ≠ 0 := by positivity
  have hs : (2:ℝ)^b + integerPower b J i ≠ 0 := by positivity
  have he : ((integerPower b J i : ℝ) / 2^b /
      (1 + (integerPower b J i : ℝ) / 2^b)) * 2^b =
      (((integerPower b J i * 2^b : ℕ) : ℝ) /
       ((2^b + integerPower b J i : ℕ) : ℝ)) := by
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
  rw [he, Nat.floor_div_eq_div]

theorem integerPower_lt (b J : ℕ) (hJ : 2 ≤ J) (i : ℕ) :
    integerPower b J i < 2^b := by
  induction i with
  | zero =>
    simp only [integerPower]
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < J)).2
    have hp : 0 < 2^b := by positivity
    nlinarith [Nat.sub_add_cancel (show 1 ≤ J by omega)]
  | succ i ih =>
    simp only [integerPower]
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^b)).2
    nlinarith

theorem integerThreshold_lt (b J i : ℕ) : integerThreshold b J i < 2^b := by
  unfold integerThreshold
  apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2^b + integerPower b J i)).2
  have hp : 0 < 2^b := by positivity
  nlinarith

end PathPrinting.Comparison
