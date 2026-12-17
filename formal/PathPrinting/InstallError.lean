module

public import PathPrinting.InstallRisk

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Ten

theorem probe_error {N : ℝ} {k K : ℕ} (hn : 1024 ≤ N)
    (hk : (k:ℝ) ≤ N^2) (hK : (K:ℝ) ≤ 2*N) :
    N^10 * Real.exp (-(N^5)) ≤ target N k / 30 := by
  have hn' : 1 ≤ N := by linarith
  have hp : 0 < N := by linarith
  have ht : 0 < target N k := by unfold target; positivity
  have htrial : 0 < trial N k K := by unfold trial target; positivity
  have hcomp : 30 / target N k ≤ 4 / trial N k K := by
    unfold trial
    have hb : 30 ≤ 4 * (24*((K:ℝ)+2+2*N^6)) := by
      have : 0 ≤ (K:ℝ) := by positivity
      have : 0 ≤ N^6 := by positivity
      nlinarith
    field_simp
    nlinarith
  have hl := le_trans (Real.log_le_log (by positivity : 0 < 30 / target N k) hcomp)
    (trial_log hn' hk hK)
  have hN2 : 1010 ≤ N^2 := by nlinarith [sq_nonneg (N-1024)]
  have hN3 : N ≤ N^3 := by nlinarith [sq_nonneg (N-1)]
  have hpower : 10*N + 1000*N^3 ≤ N^5 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hN2) (show 0 ≤ N^3 by positivity)]
  have hlog : Real.log (N^10 * (30 / target N k)) ≤ N^5 := by
    rw [Real.log_mul (by positivity : N^10 ≠ 0)
      (by positivity : 30 / target N k ≠ 0), Real.log_pow]
    have := Real.log_le_self (le_of_lt hp)
    nlinarith
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (by positivity : 0 < N^10 * (30 / target N k))] at hexp
  rw [Real.exp_neg]
  have he : 0 < Real.exp (N^5) := Real.exp_pos _
  field_simp at hexp ⊢
  nlinarith

theorem small_error {N : ℝ} (hn : 1024 ≤ N) :
    Real.exp (-(N^5)) ≤ 1/N^10 := by
  have hp : 0 < N := by linarith
  have hN2 : 10 ≤ N^2 := by nlinarith [sq_nonneg (N-1024)]
  have hN3 : N ≤ N^3 := by nlinarith [sq_nonneg (N-1)]
  have hpower : 10*N ≤ N^5 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hN2) (show 0 ≤ N^3 by positivity)]
  have hlog : Real.log (N^10) ≤ N^5 := by
    rw [Real.log_pow]
    norm_num
    have := Real.log_le_self (le_of_lt hp)
    nlinarith
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (by positivity : 0 < N^10)] at hexp
  rw [Real.exp_neg]
  have he : 0 < Real.exp (N^5) := Real.exp_pos _
  have hn10 : 0 < N^10 := by positivity
  simpa only [one_div] using one_div_le_one_div_of_le hn10 hexp

end PathPrinting.Electrical.Ten

