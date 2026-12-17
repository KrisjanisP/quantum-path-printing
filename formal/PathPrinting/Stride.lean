module

public import PathPrinting.Gap
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Ring.Pow

@[expose] public section
noncomputable section
namespace PathPrinting.SeedWalk

def spacing (N : ℕ) := 200000 * (6 * Nat.clog 2 N)

lemma half_after (r : ℝ) (hr : 0 ≤ r) (k : ℕ) (hk : 0 < k)
    (h : r * (1 + 1/(k:ℝ)) ≤ 1) : r^k ≤ 1/2 := by
  have ha : 0 < (k:ℝ) := by exact_mod_cast hk
  have ht : 2 ≤ (1+1/(k:ℝ))^k := by
    apply le_trans _ (one_add_mul_le_pow (a := 1/(k:ℝ)) (by linarith [one_div_pos.mpr ha]) k)
    field_simp
    norm_num
  have hp := pow_le_pow_left₀ (mul_nonneg hr (by positivity)) h k
  rw [mul_pow,one_pow] at hp
  exact (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    ((mul_le_mul_of_nonneg_left ht (pow_nonneg hr _)).trans hp)

lemma stride_bound (N k : ℕ) (r : ℝ) (hr : 0 ≤ r)
    (hk : r^k ≤ 1/2) (hN : 0 < N) : r^(k * (6 * Nat.clog 2 N)) ≤ 1/(N:ℝ)^6 := by
  have hNreal : (0:ℝ) < N := by exact_mod_cast hN
  have hclog : (N:ℝ) ≤ (2:ℝ)^Nat.clog 2 N := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) N
  have hinv := one_div_le_one_div_of_le hNreal hclog
  rw [pow_mul]
  apply (pow_le_pow_left₀ (pow_nonneg hr _) hk _).trans
  rw [Nat.mul_comm, pow_mul, one_div_pow, ← one_div_pow (N:ℝ) 6]
  exact pow_le_pow_left₀ (by positivity) hinv _

theorem spacing_le (N : ℕ) (hN : 0 < N) :
    rate ^ spacing N ≤ 1 / (N:ℝ)^6 :=
  stride_bound N 200000 rate rate_range.1
    (half_after _ rate_range.1 _ (by decide) (by norm_num [rate])) hN

theorem tail_le (N L : ℕ) (hN : 2 ≤ N) (hL : 10 ≤ L) :
    (2:ℝ)^L * (2*(1/(N:ℝ)^6))^((L+1)/2-1) ≤ 1/(N:ℝ)^L := by
  let k := (L+1)/2-1
  have hk : 2*L ≤ 5*k := by dsimp [k]; omega
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : (0:ℝ) < N := by linarith
  have hp : (2:ℝ)^(L+k) * (N:ℝ)^L ≤ (N:ℝ)^(6*k) := by
    calc
      _ ≤ (N:ℝ)^(L+k) * (N:ℝ)^L :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hn _) (by positivity)
      _ = (N:ℝ)^(2*L+k) := by rw [← pow_add]; congr 1; omega
      _ ≤ (N:ℝ)^(6*k) := pow_le_pow_right₀ (by linarith) (by omega)
  change (2:ℝ)^L * (2*(1/(N:ℝ)^6))^k ≤ 1/(N:ℝ)^L
  rw [show (2:ℝ)*(1/(N:ℝ)^6) = 2/(N:ℝ)^6 by ring, div_pow,← mul_div_assoc,
    div_le_div_iff₀ (pow_pos (pow_pos hn0 6) k) (pow_pos hn0 L),one_mul,← pow_mul,← pow_add]
  exact hp

end PathPrinting.SeedWalk
