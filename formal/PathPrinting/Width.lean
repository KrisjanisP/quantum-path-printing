module

public import PathPrinting.BucketGrid
public import Mathlib.Data.Nat.Log

@[expose] public section

namespace PathPrinting.Hash

def widthExp (r M : ℕ) : Fin (r+1) :=
  ⟨r - Nat.clog 2 M, by omega⟩

theorem width_spec (r M : ℕ) (hm : 0 < M) (hr : M ≤ 2^r) :
    2^(widthExp r M).val * M ≤ 2^r ∧
      2^r < 2 * 2^(widthExp r M).val * M := by
  have hc : Nat.clog 2 M ≤ r := Nat.clog_le_of_le_pow hr
  have hl : M ≤ 2^Nat.clog 2 M := Nat.le_pow_clog (by decide) M
  have hu : 2^Nat.clog 2 M < 2*M := by
    by_cases h : M = 1
    · subst M
      simp
    · have hM : 1 < M := by omega
      have hp := Nat.pow_pred_clog_lt_self (b := 2) (by decide) hM
      have hcpos : 0 < Nat.clog 2 M := Nat.clog_pos (by decide) hM
      have he : (Nat.clog 2 M).pred + 1 = Nat.clog 2 M :=
        Nat.succ_pred_eq_of_pos hcpos
      rw [← he, pow_succ]
      omega
  have heq : 2^(r - Nat.clog 2 M) * 2^Nat.clog 2 M = 2^r :=
    Nat.pow_sub_mul_pow 2 hc
  have hleft := Nat.mul_le_mul_left (2^(r - Nat.clog 2 M)) hl
  have hright := Nat.mul_lt_mul_of_pos_left hu (show 0 < 2^(r - Nat.clog 2 M) by positivity)
  simp only [widthExp] at *
  constructor
  · omega
  · nlinarith

theorem grid_index_lt (m t w k U r : ℕ) (hm : 0 < m) (hw : 0 < w)
    (hkw : k*w < t) (hsmall : 8*t*m ≤ 2^r)
    (hscale : 2^r ≤ 128*w*U) : k*m < 16*U := by
  have hmul := Nat.mul_lt_mul_of_pos_right hkw hm
  have hcancel : (k*m)*w < (16*U)*w := by nlinarith
  exact (Nat.mul_lt_mul_right hw).mp hcancel

end PathPrinting.Hash
