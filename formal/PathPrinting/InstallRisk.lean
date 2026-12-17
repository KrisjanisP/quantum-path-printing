module

public import PathPrinting.PrintRisk

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Ten

def target (N : ℝ) (k : ℕ) :=
  Real.exp (-(N^2))/(12*(N^6+1))^(2*k)

def trial (N : ℝ) (k K : ℕ) :=
  target N k / (24*((K:ℝ)+2+2*N^6))

theorem trial_log {N : ℝ} {k K : ℕ} (hn : 1 ≤ N)
    (hk : (k:ℝ) ≤ N^2) (hK : (K:ℝ) ≤ 2*N) :
    Real.log (4/trial N k K) ≤ 1000*N^3 := by
  have hN : 0 < N := by linarith
  have hN6 : 1 ≤ N^6 := one_le_pow₀ hn
  have hN2 : 1 ≤ N^2 := one_le_pow₀ hn
  have hN3 : 1 ≤ N^3 := one_le_pow₀ hn
  have hNK : 0 ≤ (K:ℝ) := by positivity
  have hA : 0 < 12*(N^6+1) := by positivity
  have hB : 0 < 24*((K:ℝ)+2+2*N^6) := by positivity
  have he : 0 < Real.exp (-(N^2)) := Real.exp_pos _
  have hbound : 4/trial N k K ≤
      (576*N^6)*(12*(N^6+1))^(2*k) / Real.exp (-(N^2)) := by
    unfold trial target
    have hn6 : N ≤ N^6 := by nlinarith [sq_nonneg (N^2-N), sq_nonneg (N^3-N)]
    have hh : 24*((K:ℝ)+2+2*N^6) ≤ 144*N^6 := by nlinarith
    have hp : 0 ≤ (12*(N^6+1))^(2*k) := by positivity
    field_simp
    nlinarith
  have hp : 0 < (576*N^6)*(12*(N^6+1))^(2*k) / Real.exp (-(N^2)) := by positivity
  have ht : 0 < 4/trial N k K := by
    unfold trial target
    positivity
  have hlog := Real.log_le_log ht hbound
  rw [Real.log_div (by positivity : (576:ℝ)*N^6*(12*(N^6+1))^(2*k) ≠ 0)
    (ne_of_gt he), Real.log_mul (by positivity : (576:ℝ)*N^6 ≠ 0)
    (by positivity : (12*(N^6+1))^(2*k) ≠ 0),
    Real.log_mul (by norm_num : (576:ℝ) ≠ 0) (by positivity : N^6 ≠ 0),
    Real.log_pow, Real.log_pow, Real.log_exp] at hlog
  have hlN : Real.log N ≤ N := Real.log_le_self (le_of_lt hN)
  have hl576 : Real.log 576 ≤ 576 := Real.log_le_self (by norm_num)
  have hbase : 12*(N^6+1) ≤ 24*N^6 := by nlinarith
  have hlbase := Real.log_le_log hA hbase
  rw [Real.log_mul (by norm_num : (24:ℝ) ≠ 0) (by positivity : N^6 ≠ 0),
    Real.log_pow] at hlbase
  norm_num at hlbase
  have hl24 : Real.log 24 ≤ 24 := Real.log_le_self (by norm_num)
  have hk0 : 0 ≤ (k:ℝ) := by positivity
  have hlbase' : Real.log (12*(N^6+1)) ≤ 24+6*N := by linarith
  have hprod : (k:ℝ) * Real.log (12*(N^6+1)) ≤ N^2*(24+6*N) := by
    calc
      _ ≤ (k:ℝ)*(24+6*N) := mul_le_mul_of_nonneg_left hlbase' hk0
      _ ≤ N^2*(24+6*N) := mul_le_mul_of_nonneg_right hk (by positivity)
  have hN23 : N^2 ≤ N^3 := by nlinarith [sq_nonneg (N-1)]
  have hN13 : N ≤ N^3 := by nlinarith
  push_cast at hlog
  nlinarith

theorem target_le {N α : ℝ} {n : ℕ} (k : ℕ) (hn : 1 ≤ (n:ℝ))
    (hlog : Real.log n ≤ N) (ha : 0 ≤ α) (ha' : α ≤ N) :
    (12*(N^6+1))^(2*k)*target N k ≤ (n:ℝ)^(-α) := by
  have hnpos : 0 < (n:ℝ) := by linarith
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn
  have hN : 0 ≤ N := by linarith
  have hp : (12*(N^6+1))^(2*k) ≠ 0 := by positivity
  unfold target
  rw [mul_div_cancel₀ _ hp, Real.rpow_def_of_pos hnpos]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hlog),
    mul_nonneg hN (sub_nonneg.mpr ha')]

end PathPrinting.Electrical.Ten
