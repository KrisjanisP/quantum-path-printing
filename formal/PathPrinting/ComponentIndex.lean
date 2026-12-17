module

public import PathPrinting.Fixed
public import PathPrinting.Width

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open Schedule

/-- Last calibration index for a rounded diameter 2^b and a known
capacity budget U. The first term bounds even malformed inputs. -/
def componentIndex (n b U : ℕ) :=
  min (5+b+Nat.clog 2 n) (4+(b+Nat.clog 2 U+1)/2)

theorem componentIndex_le (n b U : ℕ) :
    componentIndex n b U ≤ 5+b+Nat.clog 2 n := min_le_left _ _

theorem componentIndex_eq {n U : ℕ} (b : ℕ) (hU : U ≤ 2*n^2) :
    componentIndex n b U = 4+(b+Nat.clog 2 U+1)/2 := by
  have hu : Nat.clog 2 U ≤ 1 + 2 * Nat.clog 2 n := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add,pow_one,Nat.mul_comm 2 (Nat.clog 2 n),pow_mul]
    exact hU.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _))
  exact min_eq_right (by omega)

/-- The last clock still suffices for calibration even if the whole
known budget lies in the queried component. -/
theorem componentIndex_enough {n U : ℕ} (b : ℕ) (hU : U ≤ 2*n^2) :
    1024 * 2^b * U ≤ (tick (componentIndex n b U))^2 := by
  calc
    _ ≤ 1024 * 2^b * 2^Nat.clog 2 U :=
      Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)
    _ = 2^(10+b+Nat.clog 2 U) := by simp only [pow_add]; rfl
    _ ≤ _ := by
      rw [tick,← pow_mul,componentIndex_eq b hU]
      exact Nat.pow_le_pow_right (by decide) (by omega)

theorem round_le_twice {k : ℕ} (hk : 0 < k) : 2^Nat.clog 2 k ≤ 2*k := by
  have h := (Hash.width_spec _ k hk (Nat.le_pow_clog (by decide) _)).2
  simpa [Hash.widthExp] using h.le

theorem componentIndex_sq (n b : ℕ) {U : ℕ} (hu : 0 < U) :
    (tick (componentIndex n b U))^2 ≤ 4096 * 2^b * U := by
  have hk : componentIndex n b U ≤ 4+(b+Nat.clog 2 U+1)/2 := min_le_right _ _
  calc
    _ ≤ 2^(11+b+Nat.clog 2 U) := by
      rw [tick,← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2048 * 2^b * 2^Nat.clog 2 U := by simp only [pow_add]; rfl
    _ ≤ 2048 * 2^b * (2*U) := Nat.mul_le_mul_left _ (round_le_twice hu)
    _ = _ := by ring

/-- The largest follow-up clock is bounded before any replies are
known. H is the unrounded hierarchy allowance for the queried level. -/
theorem componentIndex_long (n : ℕ) {H U M : ℕ}
    (hh : 0 < H) (hu : 0 < U) (hm : U ≤ M) :
    (longClock (componentIndex n (Nat.clog 2 H) U) : ℝ) ≤
      131072 * Real.sqrt ((H:ℝ)*M) := by
  have h₁ := componentIndex_sq n (Nat.clog 2 H) hu
  have h₂ : (longClock (componentIndex n (Nat.clog 2 H) U))^2 ≤ 131072^2 * (H*M) := by
    rw [longClock,mul_pow]
    calc
      _ ≤ 1024^2 * (4096 * (2*H) * M) := by
        apply Nat.mul_le_mul_left
        exact h₁.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (round_le_twice hh)) hm)
      _ ≤ _ := by ring_nf; omega
  have h₃ : (longClock (componentIndex n (Nat.clog 2 H) U) : ℝ)^2 ≤
      (131072:ℝ)^2 * ((H:ℝ)*M) := by exact_mod_cast h₂
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact h₃

end PathPrinting.Forest
