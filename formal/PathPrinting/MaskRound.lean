module

public import PathPrinting.MaskLevel
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin

def rate (d g : ℕ) : ℝ := 1-(1/2:ℝ)^d+1/2^g

theorem rate_round {d g U t : ℕ} (hd : 1 ≤ d) (hg : d+1 ≤ g)
    (hu : 1 ≤ U) (ht : U ≤ 2^t) :
    ∃ j ≤ 2^(d+1)*t, rate d g ^ j * U ≤ 1 ∧ 1 ≤ rate d g ^ j * (2*U:ℕ) := by
  let r := rate d g
  let a := (1/2:ℝ)^(d+1)
  let m : ℕ := 2^(d+1)
  change ∃ j ≤ m*t, r^j * U ≤ 1 ∧ 1 ≤ r^j * (2*U:ℕ)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hd' : (1/2:ℝ)^d ≤ 1/2 := by
    simpa only [pow_one] using
      pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) hd
  have hg' : 1/(2:ℝ)^g ≤ a := by
    simpa only [a, div_pow, one_pow] using
      pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) ≤ 1) hg
  have hda : (1/2:ℝ)^d = 2*a := by
    dsimp [a]
    rw [pow_succ]
    ring
  have hrlo : 1/2 ≤ r := by
    dsimp [r, rate]
    linarith [show 0 ≤ 1/(2:ℝ)^g by positivity]
  have hr0 : 0 ≤ r := by linarith
  have hra : r + a ≤ 1 := by
    dsimp only [r, rate]
    linarith
  have hr1 : r ≤ 1 := by linarith
  have hma : (m:ℝ)*a = 1 := by
    dsimp [m, a]
    rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
    norm_num
  have hber : 2 ≤ (1+a)^m := by
    have h := one_add_mul_le_pow (show -2 ≤ a by linarith) m
    rw [hma] at h
    exact (by norm_num : (2:ℝ) ≤ 1+1).trans h
  have hmul : (1+a)*r ≤ 1 := by
    linarith [mul_le_mul_of_nonneg_left hr1 ha]
  have hhalf : r^m ≤ 1/2 := by
    have h : 2 * r^m ≤ 1 := calc
      2 * r^m ≤ (1+a)^m * r^m := mul_le_mul_of_nonneg_right hber (pow_nonneg hr0 _)
      _ = ((1+a)*r)^m := (mul_pow ..).symm
      _ ≤ 1 := pow_le_one₀ (mul_nonneg (by linarith) hr0) hmul
    linarith
  have ht' : (U:ℝ) ≤ (2:ℝ)^t := by exact_mod_cast ht
  have hend : r^(m*t) * U ≤ 1 := calc
    r^(m*t) * U = (r^m)^t * U := by rw [pow_mul]
    _ ≤ (1/2:ℝ)^t * U :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg hr0 _) hhalf _) (by positivity)
    _ ≤ (1/2:ℝ)^t * (2:ℝ)^t := mul_le_mul_of_nonneg_left ht' (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num
  let good (j : ℕ) : Prop := r^j * U ≤ 1
  have hex : ∃ j, good j := ⟨m*t, hend⟩
  classical
  let j := Nat.find hex
  refine ⟨j, Nat.find_min' hex hend, Nat.find_spec hex, ?_⟩
  cases hj : j with
  | zero =>
    have hu' : (1:ℝ) ≤ ((2*U:ℕ):ℝ) := by
      exact_mod_cast (show 1 ≤ 2*U by omega)
    simpa using hu'
  | succ k =>
    have hk : ¬good k := Nat.find_min hex (show k < j by omega)
    have hprev : 1 < r^k * U := lt_of_not_ge hk
    have hstep : (1/2:ℝ) * (r^k * U) ≤ r * (r^k * U) :=
      mul_le_mul_of_nonneg_right hrlo (mul_nonneg (pow_nonneg hr0 _) (by positivity))
    rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    nlinarith

end PathPrinting.Blocks.Thin
