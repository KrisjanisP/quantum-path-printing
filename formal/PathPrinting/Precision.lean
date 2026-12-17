module

public import PathPrinting.FiniteReading
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section
noncomputable section

namespace PathPrinting.Slots

def precisionStages (J a : ℕ) : ℕ := Nat.clog 2 (J * (a+2))
def precisionBits (J a : ℕ) : ℕ := precisionStages J a + a + 3

theorem precisionStages_bounds (J a : ℕ) (hJ : 2 ≤ J) :
    J*(a+2) ≤ 2^(precisionStages J a) ∧
      2^(precisionStages J a) < 2*(J*(a+2)) := by
  have hn : 1 < J*(a+2) := by nlinarith
  constructor
  · exact Nat.le_pow_clog (by decide) _
  · have hp := Nat.pow_pred_clog_lt_self (b := 2) (by decide) hn
    have hk := Nat.clog_pos (b := 2) (by decide) hn
    have he : Nat.clog 2 (J*(a+2)) = (Nat.clog 2 (J*(a+2))).pred + 1 := (Nat.succ_pred_eq_of_pos hk).symm
    dsimp [precisionStages]
    rw [he, pow_succ]
    omega

theorem clock_pow_le_half (J : ℕ) (hJ : 2 ≤ J) :
    (1-1/(J:ℝ))^J ≤ (1:ℝ)/2 := by
  have hj : (2:ℝ) ≤ J := by exact_mod_cast hJ
  have hj0 : 0 < (J:ℝ) := by linarith
  have hx : 0 ≤ 1/(J:ℝ) := by positivity
  have hz : 0 ≤ 1-1/(J:ℝ) := le_of_lt (clock_z (J := (J:ℝ)) hj).1
  have hb := one_add_mul_le_pow (a := 1/(J:ℝ)) (by linarith) J
  have htwo : 2 ≤ (1+1/(J:ℝ))^J := by
    have hdiv : (J:ℝ)*(1/(J:ℝ)) = 1 := by field_simp
    linarith
  have hprod : (1-1/(J:ℝ)) * (1+1/(J:ℝ)) ≤ 1 := by nlinarith [sq_nonneg (1/(J:ℝ))]
  have hp := pow_le_pow_left₀ (mul_nonneg hz (by positivity : 0 ≤ 1+1/(J:ℝ))) hprod J
  rw [mul_pow, one_pow] at hp
  have hzn : 0 ≤ (1-1/(J:ℝ))^J := pow_nonneg hz _
  nlinarith [mul_nonneg hzn (sub_nonneg.mpr htwo)]

theorem precision_delta (J a : ℕ) (hJ : 2 ≤ J) :
    delta (precisionBits J a) (precisionStages J a) (1-1/(J:ℝ)) ≤ 1/(2:ℝ)^a := by
  let k := precisionStages J a
  let z : ℝ := 1-1/(J:ℝ)
  have hj : (2:ℝ) ≤ J := by exact_mod_cast hJ
  have hz : 0 ≤ z := le_of_lt (clock_z (J := (J:ℝ)) hj).1
  have hz1 : z ≤ 1 := le_of_lt (clock_z (J := (J:ℝ)) hj).2
  have hpow : z^J ≤ (1:ℝ)/2 := clock_pow_le_half J hJ
  have hk : J*(a+2) ≤ 2^k := (precisionStages_bounds J a hJ).1
  have htrunc : z^(2^k) ≤ ((1:ℝ)/2)^(a+2) := by
    calc
      z^(2^k) ≤ z^(J*(a+2)) := pow_le_pow_of_le_one hz hz1 hk
      _ = (z^J)^(a+2) := by rw [pow_mul]
      _ ≤ ((1:ℝ)/2)^(a+2) := pow_le_pow_left₀ (pow_nonneg hz _) hpow _
  have h2k : 0 < (2:ℝ)^k := by positivity
  have h2a : 0 < (2:ℝ)^a := by positivity
  have hround : 4*((2:ℝ)^k-1)/(2:ℝ)^(k+a+3) ≤ 1/(2:ℝ)^(a+1) := by
    rw [show (2:ℝ)^(a+1) = 2^a*2 by rw [pow_succ]]
    rw [pow_add, pow_add]
    norm_num only [show (2:ℝ)^3 = 8 by norm_num]
    field_simp
    nlinarith
  have htrunc' : 2*z^(2^k) ≤ 1/(2:ℝ)^(a+1) := by
    rw [pow_add] at htrunc
    norm_num only [div_pow, one_pow, show (2:ℝ)^2 = 4 by norm_num] at htrunc
    rw [pow_succ]
    apply (le_div_iff₀ (by positivity)).2
    have ht0 : z^(2^k) ≤ 1/((2:ℝ)^a * 4) := by
      convert htrunc using 1; ring
    have ht := (le_div_iff₀ (by positivity : 0 < (2:ℝ)^a * 4)).1 ht0
    nlinarith
  change 2*z^(2^k) + 4*((2:ℝ)^k-1)/(2:ℝ)^(k+a+3) ≤ 1/(2:ℝ)^a
  have hid : 1/(2:ℝ)^(a+1) + 1/(2:ℝ)^(a+1) = 1/(2:ℝ)^a := by
    rw [pow_succ]; field_simp; norm_num
  linarith

variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D]

theorem Layout.precision_finiteMinus_sample (L : Layout V Bool E D) (J a : ℕ) (hJ : 2 ≤ J)
    (c : V → ℝ) (h : ℝ) (hh : 0 < h) (hv : L.Valid c h) (hc : ∀ v, 0 ≤ c v)
    (F : E → ℝ) (hF : Flow.Electric L.G (L.pin true) (L.pin false) F)
    (S : Set (Option E)) :
    |Events.outcome (edgeTag Bool E D)
      (L.finiteMinus (precisionBits J a) (precisionStages J a) h J) S - edgeLaw h F S| ≤
      2 * ‖L.twoState h J 1‖ + 2 / (2:ℝ)^a := by
  have hj : (2:ℝ) ≤ J := by exact_mod_cast hJ
  have he := L.finiteMinus_sample (precisionBits J a) (precisionStages J a) c h J hh hj hv hc F hF S
  have hp := precision_delta J a hJ
  simp only [div_eq_mul_inv] at *
  linarith

end PathPrinting.Slots
