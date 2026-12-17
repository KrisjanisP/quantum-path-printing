module

public import PathPrinting.PowerEnvelope

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

theorem factorLimit_le (u : ℕ) (hu : 1 ≤ u) : factorLimit u ≤ 10^25*u^5 := by
  have h1 : u ≤ u^5 := by simpa using Nat.pow_le_pow_right hu (show 1 ≤ 5 by omega)
  have h2 : u^2 ≤ u^5 := Nat.pow_le_pow_right hu (by omega)
  have h3 : u^3 ≤ u^5 := Nat.pow_le_pow_right hu (by omega)
  have h4 : u^4 ≤ u^5 := Nat.pow_le_pow_right hu (by omega)
  unfold factorLimit sampleBound
  ring_nf
  nlinarith

theorem powerRate_le (n : ℕ) (hn : 1 ≤ Nat.clog 2 n) :
    powerRate n ≤ (10:ℝ)^45 * (4*(Nat.clog 2 n:ℝ))^72 := by
  let u : ℝ := Nat.clog 2 n
  let x : ℝ := 4*u
  have hu : 1 ≤ u := by dsimp [u]; exact_mod_cast hn
  have hx : 1 ≤ x := by dsimp [x]; linarith
  have hux : u ≤ x := by dsimp [x]; linarith
  have hu0 : 0 ≤ u := by linarith
  have hx0 : 0 ≤ x := by linarith
  have h2 : u^2 ≤ x^2 := by gcongr
  have h5 : u^5 ≤ x^5 := by gcongr
  have h4 : u^4 ≤ x^7 := by
    calc
      u^4 ≤ x^4 := by gcongr
      _ ≤ x^7 := by gcongr; norm_num
  have hf : (factorLimit (Nat.clog 2 n) : ℝ) ≤ 10^25*u^5 := by
    dsimp [u]
    exact_mod_cast factorLimit_le (Nat.clog 2 n) hn
  have hs : ((Nat.clog 2 n)^2+1 : ℝ) ≤ 2*x^2 := by
    nlinarith [sq_nonneg (u-1)]
  have hp : probeRate n ≤ (10:ℝ)^18*x^7 := by
    simp only [probeRate, sampleBound, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    change u^2 * (10^13*u^2) * 6912 ≤ _
    nlinarith
  have hw : sweepRate n ≤ (10:ℝ)^43*x^7*x^65 := by
    simp only [sweepRate, passRate, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    change ((Nat.clog 2 n : ℝ)^2+1) * ((factorLimit (Nat.clog 2 n) : ℝ)*64) *
      (8000000000000*x^65) ≤ _
    calc
      _ ≤ (2*x^2)*((10^25*u^5)*64)*(8000000000000*x^65) := by
        gcongr
      _ ≤ (2*x^2)*((10^25*x^5)*64)*(8000000000000*x^65) := by
        gcongr
      _ ≤ _ := by ring_nf; nlinarith [pow_nonneg hx0 7, pow_nonneg hx0 65]
  have hxpow : 1 ≤ x^65 := one_le_pow₀ hx
  have hp' : probeRate n ≤ (10:ℝ)^18*x^7*x^65 := by
    calc
      _ ≤ (10:ℝ)^18*x^7 := hp
      _ ≤ _ := by nlinarith [pow_nonneg hx0 7]
  calc
    powerRate n ≤ (10:ℝ)^45*x^7*x^65 := by
      simp only [powerRate]
      nlinarith [mul_nonneg (pow_nonneg hx0 7) (pow_nonneg hx0 65)]
    _ = _ := by rw [mul_assoc, ← pow_add]

end PathPrinting.Forest
