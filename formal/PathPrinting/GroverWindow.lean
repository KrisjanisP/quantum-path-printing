module

public import PathPrinting.Width
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
namespace PathPrinting.Grover

def window (n : ℕ) := 2^(1+Nat.clog 4 n)

theorem window_pos (n : ℕ) : 0 < window n := by
  unfold window
  positivity

theorem window_bounds {n : ℕ} (hn : 0 < n) :
    4*(n:ℝ) ≤ (window n:ℝ)^2 ∧ (window n:ℝ) < 4*Real.sqrt n := by
  have hl : n ≤ 4^Nat.clog 4 n := Nat.le_pow_clog (by decide) n
  have hu : 4^Nat.clog 4 n < 4*n := by
    by_cases h : n = 1
    · subst n
      simp
    · have hM : 1 < n := by omega
      have hp := Nat.pow_pred_clog_lt_self (b := 4) (by decide) hM
      have hcpos : 0 < Nat.clog 4 n := Nat.clog_pos (by decide) hM
      have he : (Nat.clog 4 n).pred + 1 = Nat.clog 4 n :=
        Nat.succ_pred_eq_of_pos hcpos
      rw [← he, pow_succ]
      omega
  have heq : (window n : ℝ)^2 = 4 * (4^Nat.clog 4 n : ℕ) := by
    simp only [window, pow_add, pow_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_pow, ← pow_mul, Nat.mul_comm (Nat.clog 4 n) 2, pow_mul]
    norm_num [mul_comm]
  have hlr : (n : ℝ) ≤ (4^Nat.clog 4 n : ℕ) := by exact_mod_cast hl
  have hur : ((4^Nat.clog 4 n : ℕ) : ℝ) < 4*n := by exact_mod_cast hu
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
  have hsp : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have hw : (0 : ℝ) ≤ window n := by positivity
  constructor
  · nlinarith
  · nlinarith

theorem ticket_bound {n : ℕ} (hn : 0 < n) :
    ((2*window n + 2:ℕ):ℝ) ≤ 10*Real.sqrt n := by
  have hb := (window_bounds hn).2
  have hs : 1 ≤ Real.sqrt n := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity),
      Real.sqrt_nonneg (n : ℝ)]
  push_cast
  nlinarith

end PathPrinting.Grover
