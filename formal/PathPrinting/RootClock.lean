module

public import PathPrinting.Schedule
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Terminal

def scaleCap (K : ℕ) := Nat.clog 2 (2*K)
def clockCap (K M : ℕ) := Nat.clog 2 (2048*K*M) / 2

theorem caps (K M : ℕ) (hk : 0 < K) (hm : 0 < M) :
    2*K ≤ 2^scaleCap K ∧ 2^scaleCap K ≤ 4*K ∧
    2048*(K:ℝ)*M ≤ (Calibration.clock (clockCap K M))^2 ∧
    (Schedule.tick (clockCap K M) : ℝ) ≤ 128 * Real.sqrt ((K:ℝ)*M) := by
  have hspos : 1 < 2*K := by omega
  have hs := Nat.le_pow_clog (by decide : 1 < 2) (2*K)
  have hsp := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hspos
  have hse : Nat.clog 2 (2*K) = (Nat.clog 2 (2*K)).pred + 1 := by
    exact (Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide : 1 < 2) hspos)).symm
  have hsupper : 2^scaleCap K ≤ 4*K := by
    unfold scaleCap
    conv_lhs => rw [hse, pow_succ]
    omega
  have hn : 1 < 2048*K*M := by nlinarith
  let e := Nat.clog 2 (2048*K*M)
  have hp := Nat.le_pow_clog (by decide : 1 < 2) (2048*K*M)
  have hpred := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn
  have hepos : 0 < e := Nat.clog_pos (by decide : 1 < 2) hn
  have he : e = e.pred + 1 := (Nat.succ_pred_eq_of_pos hepos).symm
  have hpower : 2^e < 2*(2048*K*M) := by
    rw [he, pow_succ]
    change 2 ^ e.pred < 2048 * K * M at hpred
    omega
  have hexplo : e ≤ 2*(e/2+1) := by omega
  have hexphi : 2*(e/2+1) ≤ e+2 := by omega
  have hlow : 2048*K*M ≤ (Schedule.tick (clockCap K M))^2 := by
    calc
      _ ≤ 2^e := hp
      _ ≤ 2^(2*(e/2+1)) := Nat.pow_le_pow_right (by decide) hexplo
      _ = _ := by simp [Schedule.tick, clockCap, e, ← pow_mul]; ring_nf
  have hhigh : (Schedule.tick (clockCap K M))^2 ≤ 8*(2048*K*M) := by
    calc
      _ = 2^(2*(e/2+1)) := by simp [Schedule.tick, clockCap, e, ← pow_mul]; ring_nf
      _ ≤ 2^(e+2) := Nat.pow_le_pow_right (by decide) hexphi
      _ = 4*2^e := by rw [pow_add]; norm_num; ring
      _ ≤ 8*(2048*K*M) := by omega
  have hlr : 2048*(K:ℝ)*M ≤ (Calibration.clock (clockCap K M))^2 := by
    rw [← Schedule.tick_cast]
    exact_mod_cast hlow
  have hhr : (Schedule.tick (clockCap K M) : ℝ)^2 ≤ 16384*((K:ℝ)*M) := by
    have hh : (Schedule.tick (clockCap K M) : ℝ)^2 ≤ (8:ℝ)*(2048*K*M) := by
      exact_mod_cast hhigh
    nlinarith
  have hkm : 0 ≤ (K:ℝ)*M := by positivity
  have hsqrt := Real.sq_sqrt hkm
  have hsqrtn := Real.sqrt_nonneg ((K:ℝ)*M)
  have htick : 0 ≤ (Schedule.tick (clockCap K M) : ℝ) := by positivity
  refine ⟨hs, hsupper, hlr, ?_⟩
  nlinarith

end PathPrinting.Forest.Terminal
