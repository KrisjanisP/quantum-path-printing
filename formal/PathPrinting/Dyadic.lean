module

public import PathPrinting.Approximation
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section

namespace PathPrinting.Geometric

noncomputable def roundDown (b : ℕ) (x : ℝ) : ℝ :=
  (⌊x * (2:ℝ)^b⌋₊ : ℝ) / 2^b

theorem roundDown_bounds (b : ℕ) (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ roundDown b x ∧ roundDown b x ≤ 1 := by
  have hd : 0 < (2:ℝ)^b := by positivity
  have hf := Nat.floor_le (mul_nonneg hx (le_of_lt hd))
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hd)
  · apply (div_le_one hd).2
    nlinarith

theorem roundDown_error (b : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    |roundDown b x - x| ≤ 1 / (2:ℝ)^b := by
  have hd : 0 < (2:ℝ)^b := by positivity
  have hf := Nat.floor_le (mul_nonneg hx (le_of_lt hd))
  have hf' := Nat.lt_floor_add_one (x * (2:ℝ)^b)
  have hle : roundDown b x ≤ x := by
    apply (div_le_iff₀ hd).2
    exact hf
  rw [abs_of_nonpos (sub_nonpos.mpr hle)]
  dsimp [roundDown]
  apply (le_div_iff₀ hd).2
  rw [neg_sub, sub_mul, div_mul_cancel₀ _ (ne_of_gt hd)]
  linarith

noncomputable def clockPower (b : ℕ) (z : ℝ) : ℕ → ℝ
  | 0 => roundDown b z
  | i+1 => roundDown b ((clockPower b z i)^2)

theorem clockPower_bounds (b : ℕ) (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) (i : ℕ) :
    0 ≤ clockPower b z i ∧ clockPower b z i ≤ 1 := by
  induction i with
  | zero => exact roundDown_bounds b z hz hz1
  | succ i ih =>
    exact roundDown_bounds b _ (sq_nonneg _) (by nlinarith [sq_nonneg (clockPower b z i)])

theorem clockPower_error (b : ℕ) (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) (i : ℕ) :
    |clockPower b z i - z^(2^i)| ≤ ((2:ℝ)^(i+1)-1) / 2^b := by
  have hd : 0 < (2:ℝ)^b := by positivity
  induction i with
  | zero =>
    convert roundDown_error b z hz using 1 <;> norm_num [clockPower]
  | succ i ih =>
    have hx := clockPower_bounds b z hz hz1 i
    have hy : 0 ≤ z^(2^i) ∧ z^(2^i) ≤ 1 := ⟨pow_nonneg hz _, pow_le_one₀ hz hz1⟩
    have hr := roundDown_error b ((clockPower b z i)^2) (sq_nonneg _)
    have ht : |(clockPower b z i)^2 - (z^(2^i))^2| ≤ 2 * |clockPower b z i - z^(2^i)| := by
      have he : (clockPower b z i)^2 - (z^(2^i))^2 =
          (clockPower b z i - z^(2^i)) * (clockPower b z i + z^(2^i)) := by ring
      rw [he, abs_mul, abs_of_nonneg (by linarith : 0 ≤ clockPower b z i + z^(2^i))]
      nlinarith [abs_nonneg (clockPower b z i - z^(2^i))]
    have hpow : z^(2^(i+1)) = (z^(2^i))^2 := by rw [pow_succ, pow_mul]
    rw [hpow]
    calc
      |clockPower b z (i+1) - (z^(2^i))^2| ≤
          |clockPower b z (i+1) - (clockPower b z i)^2| +
            |(clockPower b z i)^2 - (z^(2^i))^2| := by
              convert abs_add_le (clockPower b z (i+1) - (clockPower b z i)^2)
                ((clockPower b z i)^2 - (z^(2^i))^2) using 1; ring_nf
      _ ≤ ((2:ℝ)^((i+1)+1)-1) / 2^b := by
        change |roundDown b ((clockPower b z i)^2) - (clockPower b z i)^2| ≤ _ at hr
        simp only [clockPower] at *
        rw [show (2:ℝ)^((i+1)+1) = 2^(i+1)*2 by rw [pow_succ]]
        apply (le_div_iff₀ hd).2
        have hi := (le_div_iff₀ hd).1 ih
        have hh := (le_div_iff₀ hd).1 hr
        nlinarith [mul_nonneg (le_of_lt hd) (sub_nonneg.mpr ht)]

noncomputable def dyadicWeight (b : ℕ) (z : ℝ) (i : ℕ) : ℝ :=
  roundDown b (clockPower b z i / (1 + clockPower b z i))

theorem dyadicWeight_bounds (b : ℕ) (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) (i : ℕ) :
    0 ≤ dyadicWeight b z i ∧ dyadicWeight b z i ≤ 1 := by
  have hx := clockPower_bounds b z hz hz1 i
  have hd : 0 < 1 + clockPower b z i := by linarith
  exact roundDown_bounds b _ (div_nonneg hx.1 (le_of_lt hd)) ((div_le_one hd).2 (by linarith))

theorem dyadicWeight_error (b : ℕ) (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) (i : ℕ) :
    |dyadicWeight b z i - exactWeight z i| ≤ (2:ℝ)^(i+1) / 2^b := by
  let x := clockPower b z i
  let y := z^(2^i)
  have hx : 0 ≤ x := (clockPower_bounds b z hz hz1 i).1
  have hy : 0 ≤ y := pow_nonneg hz _
  have hd : 0 < (2:ℝ)^b := by positivity
  have ha : 0 < 1+x := by linarith
  have hb : 0 < 1+y := by linarith
  have hr := roundDown_error b (x/(1+x)) (div_nonneg hx (le_of_lt ha))
  have he : x/(1+x) - y/(1+y) = (x-y)/((1+x)*(1+y)) := by
    field_simp; ring
  have denom : 1 ≤ (1+x)*(1+y) := by nlinarith [mul_nonneg hx hy]
  have hdiff : |x/(1+x)-y/(1+y)| ≤ |x-y| := by
    rw [he, abs_div, abs_of_pos (mul_pos ha hb)]
    apply (div_le_iff₀ (mul_pos ha hb)).2
    nlinarith [mul_nonneg (abs_nonneg (x-y)) (sub_nonneg.mpr denom)]
  have hc := clockPower_error b z hz hz1 i
  change |x-y| ≤ _ at hc
  change |roundDown b (x/(1+x)) - y/(1+y)| ≤ _
  calc
    |roundDown b (x/(1+x)) - y/(1+y)| ≤
        |roundDown b (x/(1+x)) - x/(1+x)| + |x/(1+x)-y/(1+y)| := by
          convert abs_add_le (roundDown b (x/(1+x)) - x/(1+x)) (x/(1+x)-y/(1+y)) using 1; ring_nf
    _ ≤ (2:ℝ)^(i+1) / 2^b := by simp only [div_eq_mul_inv] at *; linarith

theorem dyadicWeight_sum_error (b : ℕ) (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) (k : ℕ) :
    ∑ i ∈ Finset.range k, |dyadicWeight b z i - exactWeight z i| ≤
      2 * ((2:ℝ)^k - 1) / 2^b := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h := dyadicWeight_error b z hz hz1 k
    rw [pow_succ] at h
    simp only [div_eq_mul_inv] at *
    linarith

theorem inverseAverage_dyadic_error {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [NormOneClass R] [CompleteSpace R] (b : ℕ) (z : ℝ) (hz : 0 ≤ z) (hz1 : z < 1)
    (U : R) (hU : ‖U‖ ≤ 1) (k : ℕ) :
    ‖inverseAverage z U - roundedProduct U (dyadicWeight b z) k‖ ≤
      2 * z^(2^k) + 4 * ((2:ℝ)^k - 1) / 2^b := by
  have h := inverseAverage_approximation_error z hz hz1 U hU (dyadicWeight b z)
    (dyadicWeight_bounds b z hz (le_of_lt hz1)) k
  have hs := dyadicWeight_sum_error b z hz (le_of_lt hz1) k
  simp only [div_eq_mul_inv] at *
  linarith

end PathPrinting.Geometric
