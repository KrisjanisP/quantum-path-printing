module

public import PathPrinting.Adversary

@[expose] public section

namespace PathPrinting.Hidden

variable {n K D T : ℕ}

private theorem size_le_quarter (hk : 4 ≤ K) (hn : n ≤ 64*K) :
    n ≤ 512*(K/4) := by
  omega

private theorem sqrt_size_le_quarter (hk : 4 ≤ K) (hn : n ≤ 64*K) :
    Real.sqrt ((n:ℝ)*K) ≤ 64*((K/4:ℕ):ℝ) := by
  have hk' : K ≤ 8*(K/4) := by omega
  have hb := Nat.mul_le_mul (size_le_quarter hk hn) hk'
  apply (Real.sqrt_le_left (by positivity)).2
  calc
    (n:ℝ)*K ≤ (512*((K/4:ℕ):ℝ)) * (8*((K/4:ℕ):ℝ)) := by exact_mod_cast hb
    _ = (64*((K/4:ℕ):ℝ))^2 := by ring

theorem list_quantum_scale (hk : 4 ≤ K) (hn : n ≤ 64*K)
    (h : ((K/4:ℕ):ℝ)*Real.sqrt (1:ℕ) ≤ 72*T) : Real.sqrt ((n:ℝ)*K) ≤ 4608*T := by
  simp only [Nat.cast_one, Real.sqrt_one, mul_one] at h
  exact (sqrt_size_le_quarter hk hn).trans (by linarith)

theorem list_classical_scale (hk : 4 ≤ K) (hn : n ≤ 64*K)
    (h : K/4*1 ≤ 6*T) : n ≤ 3072*T := by
  have hb := size_le_quarter hk hn
  omega

theorem slots_quantum_scale (hk : 4 ≤ K) (hn : n ≤ 64*K) (hd : 3 ≤ D)
    (h : ((K/4:ℕ):ℝ)*Real.sqrt (D-1:ℕ) ≤ 72*T) :
    Real.sqrt ((n:ℝ)*D*K) ≤ 9216*T := by
  have hd' : D ≤ 2*(D-1) := by omega
  have hdR : (D:ℝ) ≤ 2*((D-1:ℕ):ℝ) := by exact_mod_cast hd'
  have hs : Real.sqrt (D:ℝ) ≤ 2*Real.sqrt (D-1:ℕ) := by
    apply (Real.sqrt_le_left (by positivity)).2
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) (D-1)]
  calc
    Real.sqrt ((n:ℝ)*D*K) = Real.sqrt ((n:ℝ)*K)*Real.sqrt (D:ℝ) := by
      rw [mul_right_comm (n:ℝ), Real.sqrt_mul (by positivity)]
    _ ≤ (64*((K/4:ℕ):ℝ)) * (2*Real.sqrt (D-1:ℕ)) :=
      mul_le_mul (sqrt_size_le_quarter hk hn) hs (Real.sqrt_nonneg _) (by positivity)
    _ ≤ 9216*T := by linarith

theorem slots_classical_scale (hk : 4 ≤ K) (hn : n ≤ 64*K) (hd : 3 ≤ D)
    (h : K/4*(D-1) ≤ 6*T) : n*D ≤ 6144*T := by
  have hd' : D ≤ 2*(D-1) := by omega
  calc
    n*D ≤ (512*(K/4)) * (2*(D-1)) := Nat.mul_le_mul (size_le_quarter hk hn) hd'
    _ = 1024*(K/4*(D-1)) := by ring
    _ ≤ 6144*T := by omega

end PathPrinting.Hidden
