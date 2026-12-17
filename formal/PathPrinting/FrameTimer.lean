module

public import PathPrinting.PayPower

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Ten

theorem Ten.Public.timer_eq_ceiling {R : Rules} {g n : ℕ} {β α : ℝ}
    (h : Ten.Public R g n β α) (K : ℕ) (M : ℝ) :
    exchange n * (driver R g n).deadline (1/256) n K M = ceiling n K M :=
  congrArg (exchange n * ·) (h.deadline_eq 0 0 1 K M)

theorem Ten.Public.timer_le_ceiling {R : Rules} {g n : ℕ} {β α : ℝ}
    (h : Ten.Public R g n β α) (K : ℕ) (M : ℝ) :
    exchange n * (driver R g n).deadline (1/256) n K M ≤ ceiling n K M :=
  (h.timer_eq_ceiling K M).le

private theorem sqrt_bound {K n x : ℕ} {M : ℝ}
    (hk : K ≤ n) (hm : M ≤ 2*(n:ℝ)^2) (hn : n ≤ x) (hx : 2 ≤ x) :
    Real.sqrt (K*M) ≤ 2*(x:ℝ)^2 := by
  have hn' : (n:ℝ) ≤ x := by exact_mod_cast hn
  have hx' : (2:ℝ) ≤ x := by exact_mod_cast hx
  have hK : (K:ℝ) ≤ x := by exact_mod_cast hk.trans hn
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  calc
    (K:ℝ)*M ≤ K*(2*(n:ℝ)^2) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ ≤ (x:ℝ)*(2*(x:ℝ)^2) := by gcongr
    _ ≤ (2*(x:ℝ)^2)^2 := by
      rw [sq (2*(x:ℝ)^2)]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

private theorem rounded_bound {K n x : ℕ} {M : ℝ}
    (hk : K ≤ n) (hm : M ≤ 2*(n:ℝ)^2) (hn : n ≤ x) (hx : 2 ≤ x) (hs : size n ≤ x) :
    ⌈quote n 0 0 1 K M⌉₊ ≤ 5*x^802 := by
  have hz := sqrt_bound hk hm hn hx
  have hx' : (2:ℝ) ≤ x := by exact_mod_cast hx
  have hs' : (size n:ℝ) ≤ x := by exact_mod_cast hs
  apply Nat.ceil_le.mpr
  push_cast
  unfold quote tariff
  push_cast
  calc
    _ ≤ 1 + (x:ℝ)^800*(1+0+0+1)*(2*(x:ℝ)^2) := by gcongr
    _ = 1+4*(x:ℝ)^802 := by ring
    _ ≤ 5*(x:ℝ)^802 := by linarith [one_le_pow₀ (by linarith : 1 ≤ (x:ℝ)) (n := 802)]

set_option exponentiation.threshold 1024 in
theorem ceiling_bound {K n : ℕ} {M : ℝ} (hn : 0 < n) (hk : K ≤ n)
    (hm : M ≤ 2*(n:ℝ)^2) : ceiling n K M < 2^(830*size n) := by
  let x := 2^size n
  have hnx : n+1 ≤ x := (Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) ((logs hn).1.trans (logs hn).2.1))
  have hx : 2 ≤ x := by omega
  have hs : size n ≤ x := (Nat.lt_two_pow_self).le
  have he : exchange n ≤ 2*x^20 := by
    have h1 : 1 ≤ x^20 := Nat.one_le_pow _ _ (by omega)
    unfold exchange
    have := Nat.pow_le_pow_left hs 20
    omega
  rw [Nat.mul_comm 830,pow_mul]
  calc
    _ ≤ (2*x^20)*(5*x^802) :=
      Nat.mul_le_mul he (rounded_bound hk hm (by omega) hx hs)
    _ = 10*x^822 := by ring
    _ < x^8*x^822 := Nat.mul_lt_mul_of_pos_right
      (lt_of_lt_of_le (by decide : 10 < 2^8) (Nat.pow_le_pow_left hx _))
      (pow_pos (by omega) _)
    _ = x^830 := by rw [← pow_add]

theorem Ten.Public.timer_bound {R : Rules} {g n : ℕ} {β α : ℝ}
    (h : Ten.Public R g n β α) {K : ℕ} {M : ℝ} (hk : K ≤ n) (hm : M ≤ 2*(n:ℝ)^2) :
    exchange n * (driver R g n).deadline (1/256) n K M < 2^(830*size n) :=
  lt_of_le_of_lt (h.timer_le_ceiling K M) (ceiling_bound h.order hk hm)

end PathPrinting.Electrical
