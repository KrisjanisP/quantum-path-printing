module

public import PathPrinting.Decisions
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section

namespace PathPrinting.Forest

theorem length_estimate {l h r e : ℝ} (hl : 0 < l) (hlo : l/2 ≤ h)
    (hhi : h ≤ 4*l) (hr : 0 ≤ r) (hr' : r ≤ l)
    (he : |e - (4*h)/(4*h+r)| ≤ 1/10000) :
    |4*h*(1 / min 1 (max (1/2) e) - 1) - r| ≤ l/100 := by
  have hh : 0 < 4*h := by linarith
  have hrh : r ≤ 4*h := by linarith
  have hc := Decisions.clamped_reciprocal (4*h) r e hh hr hrh
  have hc' : |1 / min 1 (max (1/2) e) - 1 - r/(4*h)| ≤ 4/10000 := by
    linarith
  have hm := mul_le_mul_of_nonneg_left hc' hh.le
  have heq : 4*h*(1 / min 1 (max (1/2) e) - 1) - r =
      (4*h)*(1 / min 1 (max (1/2) e) - 1 - r/(4*h)) := by
    have hcanc : (4*h)*(r/(4*h)) = r := by
      field_simp [show h ≠ 0 by linarith]
    linarith
  rw [heq, abs_mul, abs_of_pos hh]
  nlinarith

theorem balance_test {l r L R : ℝ} (hl : 0 < l)
    (hL : |L-l| ≤ l/100) (hR : |R-r| ≤ l/100) :
    (4*r ≤ 3*l → 5*R ≤ 4*L) ∧ (5*R ≤ 4*L → 10*r ≤ 9*l) := by
  have hL' := abs_le.mp hL
  have hR' := abs_le.mp hR
  constructor <;> intro h <;> linarith

theorem bisection_fuel (n : ℕ) :
    9^(7*(Nat.log 2 n + 1))*n < 10^(7*(Nat.log 2 n + 1)) := by
  let k := Nat.log 2 n + 1
  have hn : n < 2^k := Nat.lt_pow_succ_log_self (by decide) n
  have hp : (2 * 9^7 : ℕ) ≤ 10^7 := by norm_num
  have hp' : (2 * 9^7)^k ≤ (10^7)^k := Nat.pow_le_pow_left hp _
  have hpos : 0 < 9^(7*k) := by positivity
  calc
    9^(7*k)*n < 9^(7*k)*2^k := Nat.mul_lt_mul_of_pos_left hn hpos
    _ = (2 * 9^7)^k := by rw [mul_pow, pow_mul]; ring
    _ ≤ (10^7)^k := hp'
    _ = 10^(7*k) := by rw [pow_mul]

end PathPrinting.Forest
