module

public import PathPrinting.Amplify

@[expose] public section
noncomputable section

namespace PathPrinting.Forest.Search

theorem sizes_upper {n b T : ℕ} (hn : 2 ≤ n) (hb : b ≤ Nat.clog 2 n + 128)
    (ht : T ≤ (2^Nat.clog 2 n)^100) :
    trialCount T (n^b) ≤ 10^13 * (Nat.clog 2 n)^2 ∧
      drawCount T (n^b) ≤ 10000 * (Nat.clog 2 n)^2 := by
  let u := Nat.clog 2 n
  change b ≤ u + 128 at hb
  change T ≤ (2^u)^100 at ht
  have hu : 1 ≤ u := Nat.clog_pos (by decide) (by omega)
  have hn' : n ≤ 2^u := Nat.le_pow_clog (by decide) n
  have hlT : Nat.clog 2 T ≤ u*100 := by
    simpa only [← pow_mul, Nat.clog_pow 2 _ (by decide)] using Nat.clog_mono_right 2 ht
  have hlb : Nat.clog 2 (n^b) ≤ u*b := by
    have hp : n^b ≤ (2^u)^b := Nat.pow_le_pow_left hn' b
    have hl := Nat.clog_mono_right 2 hp
    rwa [← pow_mul, Nat.clog_pow 2 _ (by decide)] at hl
  have hbu := Nat.mul_le_mul_left u hb
  have huu : u ≤ u^2 := by
    simpa only [pow_two, Nat.mul_one] using Nat.mul_le_mul_left u hu
  have hsq : 1 ≤ u^2 := hu.trans huu
  have hs : 2+Nat.clog 2 T+Nat.clog 2 (n^b) ≤ 231*u^2 := by
    nlinarith only [hlT, hlb, hbu, huu, hu]
  change trialCount T (n^b) ≤ 10^13 * u^2 ∧ drawCount T (n^b) ≤ 10000 * u^2
  unfold trialCount drawCount
  constructor <;> omega

theorem cardinal_bits {n b : ℕ} (hu : 1 ≤ Nat.clog 2 n) :
    n^b < 2^((b+1)*Nat.clog 2 n) := by
  calc
    n^b ≤ (2^Nat.clog 2 n)^b := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) b
    _ = 2^(Nat.clog 2 n*b) := by rw [pow_mul]
    _ < 2^((b+1)*Nat.clog 2 n) := by
      apply Nat.pow_lt_pow_right (by decide)
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm b (Nat.clog 2 n)]
      omega

theorem trials_upper {n b T : ℕ} (hn : 2 ≤ n) (hb : b ≤ Nat.clog 2 n + 128)
    (ht : T ≤ (2^Nat.clog 2 n)^100) :
    trialsFor T (1/(n:ℝ)^b) ≤ 10^13 * (Nat.clog 2 n)^2 := by
  rw [← Nat.cast_pow,trialsFor_inv]
  exact (sizes_upper hn hb ht).1

theorem draws_upper {n b T : ℕ} (hn : 2 ≤ n) (hb : b ≤ Nat.clog 2 n + 128)
    (ht : T ≤ (2^Nat.clog 2 n)^100) :
    drawsFor T (1/(n:ℝ)^b) ≤ 10000 * (Nat.clog 2 n)^2 := by
  rw [← Nat.cast_pow,drawsFor_inv]
  exact (sizes_upper hn hb ht).2

end PathPrinting.Forest.Search
