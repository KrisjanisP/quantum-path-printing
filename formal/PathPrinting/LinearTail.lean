module

public import PathPrinting.InstallProbe

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Ten

def localTarget (u : ℕ) (L : ℝ) :=
  Real.exp (-(((u:ℝ)+810)*L))

def localTrial (u : ℕ) (L : ℝ) (K : ℕ) :=
  localTarget u L / (24*((K:ℝ)+2+2*L^6))

def slope (R : Rules) (u : ℕ) :=
  ⌈((u:ℝ)+820)/(2*(R.q/16)^2)⌉₊+1

theorem target_local {L : ℝ} {u : ℕ} (h : (u:ℝ)+810 ≤ L) (k : ℕ) :
    target L k ≤ localTarget u L := by
  have hu : 0 ≤ (u:ℝ) := by positivity
  have hL : 0 ≤ L := by linarith
  have hp : 0 ≤ L^6 := by positivity
  have hb : 1 ≤ 12*(L^6+1) := by linarith
  unfold target localTarget
  apply (div_le_self (Real.exp_pos _).le (one_le_pow₀ hb)).trans
  apply Real.exp_le_exp.mpr
  rw [pow_two]
  exact neg_le_neg (mul_le_mul_of_nonneg_right h hL)

theorem local_log {L : ℝ} {K : ℕ} (hl : 1024 ≤ L) (hk : (K:ℝ) ≤ 2*L) (u : ℕ) :
    Real.log (4/localTrial u L K) ≤ ((u:ℝ)+820)*L := by
  have hL : 0 < L := by linarith
  have h1 : 1 ≤ L := by linarith
  have hL6 : L ≤ L^6 := by
    simpa only [pow_one] using (pow_le_pow_right₀ h1 (by decide : 1 ≤ 6))
  have h16 : 1 ≤ L^6 := h1.trans hL6
  have he : 0 < localTarget u L := Real.exp_pos _
  have ht : 0 < 4/localTrial u L K := by
    unfold localTrial
    positivity
  have hratio : 4/localTrial u L K ≤ 576*L^6/localTarget u L := by
    rw [localTrial, div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ he.le
    linarith
  have hlog := Real.log_le_log ht hratio
  rw [Real.log_div (by positivity : 576*L^6 ≠ 0) he.ne',
    Real.log_mul (by norm_num : (576:ℝ) ≠ 0) (by positivity : L^6 ≠ 0),
    Real.log_pow, localTarget, Real.log_exp] at hlog
  have hlogL : Real.log L ≤ L := Real.log_le_self hL.le
  have hlog576 : Real.log 576 ≤ 576 := Real.log_le_self (by norm_num)
  have hslack : 576+6*L ≤ 10*L := by linarith
  linarith only [hlog, hlogL, hlog576, hslack]

theorem linear_slack {R : Rules} {u L : ℕ} (hq : 0 < R.q) (hl : (1024:ℝ) ≤ L)
    (hc : 1/R.q ≤ L) (hs : slope R u ≤ L) :
    1 ≤ R.q*(↑(slope R u*L):ℝ) ∧
      ((u:ℝ)+820)*L ≤ 2*(↑(slope R u*L):ℝ)*(R.q/16)^2 ∧
      slope R u*L ≤ L^6 := by
  have hL : 1 ≤ (L:ℝ) := by linarith
  have hs1 : 1 ≤ slope R u := Nat.succ_le_succ (Nat.zero_le _)
  have hqL : 1 ≤ R.q*(L:ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ hq).mp hc
  have hLs : L ≤ slope R u*L := by
    simpa only [one_mul] using Nat.mul_le_mul_right L hs1
  have hceil : ((u:ℝ)+820)/(2*(R.q/16)^2) ≤ (slope R u:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hcoef : ((u:ℝ)+820) ≤ (slope R u:ℝ)*(2*(R.q/16)^2) :=
    (div_le_iff₀ (by positivity)).mp hceil
  refine ⟨hqL.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hLs) hq.le), ?_, ?_⟩
  · rw [Nat.cast_mul]
    calc
      _ ≤ ((slope R u:ℝ)*(2*(R.q/16)^2))*(L:ℝ) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = _ := by ring
  · calc
      _ ≤ L^2 := by rw [pow_two]; exact Nat.mul_le_mul_right L hs
      _ ≤ L^6 := pow_le_pow_right₀ (by exact_mod_cast hL) (by decide)

end PathPrinting.Electrical.Ten
