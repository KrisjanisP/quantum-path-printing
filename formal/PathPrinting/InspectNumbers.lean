module

public import PathPrinting.MaskSize

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Inspection
open Thin

def levels (w H : ℕ) := Nat.clog 2 (128*((w+1)*H))
def gap (h : ℕ) := Nat.clog 2 (16*h)
def width (n h : ℕ) := digits n 1 (gap h) (32*h)

theorem levels_bounds {w H b : ℕ} (hH : 1 ≤ H) (hu : (w+1)*H ≤ 2^b) :
    1 ≤ levels w H ∧ levels w H ≤ b+7 ∧
      128*((w+1)*H) ≤ 2^levels w H ∧ 2^levels w H ≤ 256*((w+1)*H) := by
  have hm : 1 ≤ (w+1)*H := hH.trans (Nat.le_mul_of_pos_left H (by omega))
  have hp : 128*((w+1)*H) ≤ 2^(b+7) := by
    rw [pow_add, Nat.mul_comm (2^b)]
    exact Nat.mul_le_mul_left 128 hu
  refine ⟨Nat.clog_pos (by decide) (by omega), Nat.clog_le_of_le_pow hp,
    le_up _, ?_⟩
  simpa [levels, up, ← Nat.mul_assoc] using
    (Thin.Grid.up_le (m := 128*((w+1)*H)) (by omega))

theorem gap_bounds {h : ℕ} (hh : 8 ≤ h) :
    2 ≤ gap h ∧ gap h ≤ 2*h ∧ 16*h ≤ 2^gap h ∧ 2^gap h ≤ 32*h := by
  have hlo : 1 < gap h := by
    apply (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).2
    omega
  have hi : gap h ≤ h+4 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add, Nat.mul_comm (2^h)]
    exact Nat.mul_le_mul_left 16 Nat.lt_two_pow_self.le
  refine ⟨hlo, hi.trans (by omega), le_up _, ?_⟩
  simpa [gap, up, ← Nat.mul_assoc] using
    (Thin.Grid.up_le (m := 16*h) (by omega))

theorem tape_le {n h l : ℕ} (hh : 8 ≤ h) (hn : n ≤ 2^h) (hl : l ≤ h) :
    l * width n h ≤ 348*h^2 := by
  have hn₂ : Nat.clog 2 (n*n*1) ≤ 2*h := by
    apply Nat.clog_le_of_le_pow
    rw [two_mul, pow_add, Nat.mul_one]
    exact Nat.mul_le_mul hn hn
  have hg := (gap_bounds hh).2.1
  have hw : width n h ≤ 348*h := by
    unfold width digits fieldBits
    omega
  calc
    l * width n h ≤ h*(348*h) := Nat.mul_le_mul hl hw
    _ = 348*h^2 := by ring

theorem allowance_le {h : ℕ} (hh : 8 ≤ h) :
    Thin.allowance (gap h) (32*h) ≤ 32*h*(33*h)^2*(32*h) := by
  have hg := (gap_bounds hh).2.2.2
  have hdiv : 32*h/gap h+1 ≤ 33*h := by
    have := Nat.div_le_self (32*h) (gap h)
    omega
  unfold Thin.allowance
  exact Nat.mul_le_mul (Nat.mul_le_mul hg (pow_le_pow_left₀ (Nat.zero_le _) hdiv 2)) hg

end PathPrinting.Blocks.Inspection
