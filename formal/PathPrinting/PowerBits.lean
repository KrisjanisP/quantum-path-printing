module

public import PathPrinting.PowerDeadline

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

private theorem size_bounds {n : ℕ} (hn : 20 ≤ Nat.clog 2 n) :
    n ≤ 2 ^ Nat.clog 2 n ∧ Nat.clog 2 n ≤ 2 ^ Nat.clog 2 n ∧
      20 ≤ 2 ^ Nat.clog 2 n := by
  have h : Nat.clog 2 n ≤ 2 ^ Nat.clog 2 n :=
    (Nat.lt_pow_self (by decide : 1 < 2)).le
  exact ⟨Nat.le_pow_clog (by decide) n, h, hn.trans h⟩

theorem fuel_bits {n N T : ℕ} (hn : 20 ≤ Nat.clog 2 n)
    (hN : N ≤ 4*Nat.clog 2 n) (ht : T ≤ 8*n) :
    2*(N^12*T)+1 < 2^(50*Nat.clog 2 n) := by
  let u := Nat.clog 2 n
  let x := 2^u
  obtain ⟨h₁,h₂,h₃⟩ := size_bounds hn
  change n ≤ x at h₁
  change u ≤ x at h₂
  change 20 ≤ x at h₃
  have hN' : N ≤ x^2 := by nlinarith
  have ht' : T ≤ x^2 := by nlinarith
  have hprod : N^12*T ≤ x^26 := by
    calc
      N^12*T ≤ (x^2)^12*(x^2) := Nat.mul_le_mul (Nat.pow_le_pow_left hN' _) ht'
      _ = x^26 := by rw [← pow_mul, ← pow_add]
  have hx : 2 ≤ x := by omega
  have hbig : 2*(N^12*T)+1 < x^50 := by
    have hp : 1 ≤ x^26 := Nat.one_le_pow _ _ (by omega)
    have hp' : x^26 * 3 ≤ x^50 := by
      calc
        x^26 * 3 ≤ x^26 * x^24 := Nat.mul_le_mul_left _ (by
          calc
            3 ≤ x^2 := by nlinarith
            _ ≤ x^24 := Nat.pow_le_pow_right (by omega) (by omega))
        _ = x^50 := by rw [← pow_add]
    nlinarith
  simpa [x, u, ← pow_mul, Nat.mul_comm] using hbig

theorem powerCutoff_bits {n K M : ℕ} (hn : 20 ≤ Nat.clog 2 n)
    (hk : K ≤ n) (hm : M ≤ 2*n^2) :
    powerCutoff n K M < 2^(400*Nat.clog 2 n) := by
  let u := Nat.clog 2 n
  let x : ℝ := (2:ℝ)^u
  obtain ⟨h₁,h₂,h₃⟩ := size_bounds hn
  have hnr : (n:ℝ) ≤ x := by simpa [x, u] using (show (n:ℝ) ≤ ((2 ^ Nat.clog 2 n : ℕ):ℝ) by exact_mod_cast h₁)
  have hur : (u:ℝ) ≤ x := by simpa [x, u] using (show (Nat.clog 2 n:ℝ) ≤ ((2 ^ Nat.clog 2 n : ℕ):ℝ) by exact_mod_cast h₂)
  have hxr : (20:ℝ) ≤ x := by simpa [x, u] using (show (20:ℝ) ≤ ((2 ^ Nat.clog 2 n : ℕ):ℝ) by exact_mod_cast h₃)
  have hx : 0 ≤ x := by linarith
  have h4 : 4*(u:ℝ) ≤ x^2 := by nlinarith
  have hkm : (K:ℝ)*M ≤ (x^2)^2 := by
    have hk' : (K:ℝ) ≤ n := by exact_mod_cast hk
    have hm' : (M:ℝ) ≤ 2*(n:ℝ)^2 := by exact_mod_cast hm
    have hn0 : (0:ℝ) ≤ n := by positivity
    have hM0 : (0:ℝ) ≤ M := by positivity
    have hnx : (n:ℝ)^2 ≤ x^2 := by nlinarith
    have hxa : 2*x ≤ x^2 := by nlinarith
    have hxx : 0 ≤ x^2 := sq_nonneg x
    have hnm : (K:ℝ)*M ≤ x * (2*(n:ℝ)^2) :=
      mul_le_mul (hk'.trans hnr) hm' hM0 hx
    have hmid : x * (2*(n:ℝ)^2) ≤ x * (2*x^2) := by
      exact mul_le_mul_of_nonneg_left (by nlinarith) hx
    have hend : x * (2*x^2) ≤ (x^2)^2 := by
      nlinarith [mul_le_mul_of_nonneg_right hxa hxx]
    exact hnm.trans (hmid.trans hend)
  have hs : Real.sqrt ((K:ℝ)*M) ≤ x^2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨sq_nonneg x, hkm⟩
  have h10 : (10:ℝ)^45 ≤ x^45 := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hpow : (4*(u:ℝ))^72 ≤ x^144 := by
    calc
      (4*(u:ℝ))^72 ≤ (x^2)^72 := pow_le_pow_left₀ (by positivity) h4 _
      _ = x^144 := by rw [← pow_mul]
  have hbound : (powerCutoff n K M:ℝ) ≤ x^191 + 1 := by
    calc
      _ ≤ 10^45 * (4*(u:ℝ))^72 * Real.sqrt ((K:ℝ)*M) + 1 :=
        powerCutoff_le n K M (by omega)
      _ ≤ x^45 * x^144 * x^2 + 1 := by gcongr
      _ = x^191 + 1 := by rw [← pow_add, ← pow_add]
  have hlarge : x^191 + 1 < x^400 := by
    have hp : 1 ≤ x^191 := one_le_pow₀ (by linarith)
    have hstep : x^191 * 3 ≤ x^400 := by
      calc
        _ ≤ x^191 * x^209 := by
          gcongr
          calc
            (3:ℝ) ≤ x := by linarith
            _ ≤ x^209 := by simpa using (pow_le_pow_right₀ (show (1:ℝ) ≤ x by linarith) (show 1 ≤ 209 by norm_num))
        _ = x^400 := by rw [← pow_add]
    linarith
  have hres : (powerCutoff n K M:ℝ) < (2:ℝ)^(400*u) := by
    simpa [x, ← pow_mul, Nat.mul_comm] using hbound.trans_lt hlarge
  exact_mod_cast hres

end PathPrinting.Forest
