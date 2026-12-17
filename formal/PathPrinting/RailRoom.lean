module

public import PathPrinting.LongRates

@[expose] public section

namespace PathPrinting.Hidden.Rail

theorem room {n K : ℕ} (hK : 16 ≤ K) (hlog : 16 * Nat.log 2 n ≤ K)
    (hn : 64*K ≤ n) :
    ∃ r q h : ℕ, 0 < r ∧ 0 < q ∧ 2*r = 2^h ∧ K = h+1+q+1+h ∧
      4*r*(q+3) ≤ n ∧ n ≤ 32*r*q ∧ K ≤ 2*q := by
  let l := Nat.log 2 (n / (8*K))
  let h := l+1
  let r : ℕ := 2^l
  let q := K-2*h-2
  have hdiv : 0 < 8*K := by omega
  have hpos : 0 < n / (8*K) := Nat.div_pos (by omega) hdiv
  have hr : r ≤ n / (8*K) := Nat.pow_log_le_self 2 (Nat.ne_of_gt hpos)
  have hnlog : n / (8*K) < 2^h := Nat.lt_pow_succ_log_self (by decide) _
  have hp : 2*r = 2^h := by
    change 2 * 2^l = 2^(l+1)
    rw [pow_succ, Nat.mul_comm]
  have hl : l ≤ Nat.log 2 n := Nat.log_mono_right (Nat.div_le_self n (8*K))
  have hq : K ≤ 2*q := by dsimp [q, h]; omega
  have hqroom : q+3 ≤ K := by dsimp [q, h]; omega
  have hqsum : K = h+1+q+1+h := by dsimp [q, h]; omega
  have hlarge : n ≤ 16*r*K := by
    have hn' := (Nat.div_lt_iff_lt_mul hdiv).mp hnlog
    rw [← hp] at hn'
    calc
      n ≤ (2*r)*(8*K) := hn'.le
      _ = 16*r*K := by ring
  refine ⟨r, q, h, by positivity, by omega, hp, hqsum, ?_, ?_, hq⟩
  · calc
      4*r*(q+3) ≤ 4*r*K := Nat.mul_le_mul_left _ hqroom
      _ ≤ 8*r*K := Nat.mul_le_mul_right K (Nat.mul_le_mul_right r (by decide))
      _ = r*(8*K) := by ring
      _ ≤ n := (Nat.le_div_iff_mul_le hdiv).mp hr
  · calc
      n ≤ 16*r*K := hlarge
      _ ≤ 16*r*(2*q) := Nat.mul_le_mul_left _ hq
      _ = 32*r*q := by ring

theorem slot_scale {n K D r q b T : ℕ} (hn : n ≤ 32*r*q) (hk : K ≤ 2*q)
    (hd : D ≤ 3*b) (ht : (q:ℝ)*Real.sqrt ((r*b:ℕ):ℝ) ≤ 72*T) :
    Real.sqrt ((n:ℝ)*D*K) ≤ 1152*T := by
  have hprod : n*D*K ≤ 256*q^2*(r*b) := by
    calc
      n*D*K ≤ (32*r*q)*(3*b)*(2*q) := Nat.mul_le_mul (Nat.mul_le_mul hn hd) hk
      _ = 192*(q^2*(r*b)) := by ring
      _ ≤ 256*(q^2*(r*b)) := Nat.mul_le_mul_right _ (by decide)
      _ = 256*q^2*(r*b) := by ring
  calc
    Real.sqrt ((n:ℝ)*D*K) ≤ 16*q*Real.sqrt ((r*b:ℕ):ℝ) := by
      apply (Real.sqrt_le_left (by positivity)).2
      calc
        (n:ℝ)*D*K ≤ 256*(q:ℝ)^2*((r*b:ℕ):ℝ) := by exact_mod_cast hprod
        _ = (16*q*Real.sqrt ((r*b:ℕ):ℝ))^2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          ring
    _ ≤ 1152*T := by linarith

theorem slot_classical_scale {n D r q b T : ℕ} (hn : n ≤ 32*r*q)
    (hd : D ≤ 3*b) (ht : r*q*b ≤ 6*T) : n*D ≤ 576*T := by
  calc
    n*D ≤ (32*r*q)*(3*b) := Nat.mul_le_mul hn hd
    _ = 96*(r*q*b) := by ring
    _ ≤ 576*T := by omega

end PathPrinting.Hidden.Rail
