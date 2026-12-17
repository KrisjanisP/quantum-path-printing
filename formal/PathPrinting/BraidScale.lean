module

public import PathPrinting.RailRoom

@[expose] public section

namespace PathPrinting.Hidden.Braid

theorem dimensions {n K : ℕ} (hK : 16 ≤ K) (hlog : 16 * Nat.log 2 n ≤ K)
    (hn : 64*K ≤ n) :
    ∃ r q h m e : ℕ, 0 < r ∧ 0 < q ∧ 0 < m ∧ 2*r = 2^h ∧ K = h+1+q+1+h ∧
      4*r*(q+3) ≤ n ∧ q+1 = 12*m+e ∧ n ≤ 768*r*m ∧ K ≤ 48*m := by
  obtain ⟨r, q, h, hr, hq, hp, hsum, hfit, hnq, hKq⟩ := Rail.room hK hlog hn
  have hn1024 : 2^10 ≤ n := by omega
  have hlog10 : 10 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn1024
  have hK160 : 160 ≤ K := by omega
  let m := (q+1)/12
  let e := (q+1)%12
  have hm : 0 < m := by dsimp [m]; omega
  have he : e < 12 := Nat.mod_lt _ (by decide)
  have hqe : q+1 = 12*m+e := (Nat.div_add_mod (q+1) 12).symm
  have hqm : q ≤ 24*m := by omega
  refine ⟨r, q, h, m, e, hr, hq, hm, hp, hsum, hfit, hqe, ?_, by omega⟩
  calc
    n ≤ 32*r*q := hnq
    _ ≤ 32*r*(24*m) := Nat.mul_le_mul_left _ hqm
    _ = 768*r*m := by ring

theorem scale {n K r m T : ℕ} (hn : n ≤ 768*r*m) (hk : K ≤ 48*m)
    (ht : (r:ℝ)*m*Real.sqrt m ≤ 1296*T) :
    (n:ℝ)*Real.sqrt K ≤ 6967296*T := by
  have hsqrt : Real.sqrt K ≤ 7*Real.sqrt m := by
    apply (Real.sqrt_le_left (by positivity)).2
    calc
      (K:ℝ) ≤ 49*(m:ℝ) := by exact_mod_cast (show K ≤ 49*m by omega)
      _ = (7*Real.sqrt m)^2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hn' : (n:ℝ) ≤ 768*(r:ℝ)*m := by exact_mod_cast hn
  calc
    (n:ℝ)*Real.sqrt K ≤ (768*(r:ℝ)*m)*(7*Real.sqrt m) :=
      mul_le_mul hn' hsqrt (Real.sqrt_nonneg _) (by positivity)
    _ = (768*7)*((r:ℝ)*m*Real.sqrt m) := by ring
    _ ≤ (768*7)*(1296*T) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = 6967296*T := by ring

end PathPrinting.Hidden.Braid

namespace PathPrinting.Hidden.Span

theorem dimensions {n K : ℕ} (hK : 16 ≤ K) (hlog : 16 * Nat.log 2 n ≤ K)
    (hn : 64*K ≤ n) :
    ∃ r u h : ℕ, 0 < r ∧ 0 < u ∧ 2*r = 2^h ∧ K = u+h+1+h ∧
      8*r+u ≤ n ∧ n ≤ 32*r := by
  let l := Nat.log 2 (n / 16)
  let h := l+1
  let r : ℕ := 2^l
  let u := K-2*h-1
  have hpos : 0 < n / 16 := by omega
  have hr : r ≤ n / 16 := Nat.pow_log_le_self 2 (Nat.ne_of_gt hpos)
  have hnlog : n / 16 < 2^h := Nat.lt_pow_succ_log_self (by decide) _
  have hp : 2*r = 2^h := by
    change 2 * 2^l = 2^(l+1)
    rw [pow_succ, Nat.mul_comm]
  have hl : l ≤ Nat.log 2 n := Nat.log_mono_right (Nat.div_le_self n 16)
  have hu : 0 < u := by dsimp [u, h]; omega
  have hsum : K = u+h+1+h := by dsimp [u, h]; omega
  have h16r := (Nat.le_div_iff_mul_le (by decide : 0 < 16)).mp hr
  have hn' := (Nat.div_lt_iff_lt_mul (by decide : 0 < 16)).mp hnlog
  rw [← hp] at hn'
  exact ⟨r, u, h, by positivity, hu, hp, hsum, by omega, by omega⟩

end PathPrinting.Hidden.Span
