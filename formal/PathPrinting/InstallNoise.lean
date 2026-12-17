module

public import PathPrinting.LightTune

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Rules

theorem Fit.load_bound {R : Rules} {K n : ℕ} {N : ℝ} (h : R.Fit)
    (hn : 16 ≤ N) (hk : (K:ℝ) ≤ 2*N)
    (hl : (Nat.clog 2 (n+1):ℝ) ≤ N)
    (hb : chargeBase R.γ (fractionFloor R.q) 4 1 ≤ N) (he : R.extra ≤ N) :
    R.load (K+1) n ≤ N^3 := by
  have hn0 : 0 ≤ N := by linarith
  have hbase := h.base_pos
  have hp := mul_le_mul hl (show chargeBase R.γ (fractionFloor R.q) 4 1 +
      ((K:ℝ)+1+5) ≤ 4*N by linarith) (by positivity) hn0
  have hs : N ≤ N^2 := by nlinarith
  have hz : 0 ≤ N^2 * (N-11) :=
    mul_nonneg (by positivity) (by linarith)
  have hc : 11*N^2 ≤ N^3 := by nlinarith
  unfold load
  push_cast
  nlinarith

theorem Fit.noise_load {R : Rules} {K n : ℕ} {N : ℝ} (h : R.Fit)
    (hn : 16 ≤ N) (hk : (K:ℝ) ≤ 2*N)
    (hl : (Nat.clog 2 (n+1):ℝ) ≤ N)
    (hb : chargeBase R.γ (fractionFloor R.q) 4 1 ≤ N) (he : R.extra ≤ N)
    (hr : 8/R.rate ≤ N) :
    R.load (K+1) n*(1/N^10) ≤ R.rate/8 := by
  have hn0 : 0 < N := by linarith
  have hp : 0 < R.rate := h.rate_pos
  have hpow : N^4 ≤ N^10 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hrate : 8 ≤ N*R.rate := (div_le_iff₀ hp).mp hr
  have hload := h.load_bound hn hk hl hb he
  have htarget : 8 * N^3 ≤ R.rate * N^10 := by
    have ht := mul_le_mul_of_nonneg_right hrate (show 0 ≤ N^3 by positivity)
    have ht' := mul_le_mul_of_nonneg_left hpow hp.le
    nlinarith
  have hden : 0 < N^10 := by positivity
  rw [mul_one_div]
  apply (div_le_iff₀ hden).2
  nlinarith

end PathPrinting.Electrical.Rules

