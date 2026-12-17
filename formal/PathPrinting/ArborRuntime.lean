module

public import PathPrinting.StreamModels
public import PathPrinting.WholeRoot

@[expose] public section
namespace PathPrinting.Forest.Arbor

/-- The power coefficient, computed entirely in natural numbers. -/
def rate (n : ℕ) : ℕ :=
  let u := Nat.clog 2 n
  let probe := u^2 * sampleBound u * 6912
  let pass := 8000000000000 * (4*u)^65
  let sweep := (u^2+1) * (factorLimit u * 64) * pass
  probe + (probe + sweep)

private theorem rate_cast (n : ℕ) : (rate n : ℝ) = powerRate n := by
  simp only [rate, powerRate, probeRate, sweepRate, passRate, Nat.cast_add,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

/-- The exact public deadline, computed without real arithmetic. -/
def deadline (n K M : ℕ) : ℕ := Electrical.ceilRoot ((rate n)^2*K*M)

theorem deadline_eq (n K M : ℕ) : deadline n K M = powerCutoff n K M := by
  rw [deadline, Electrical.ceilRoot_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    mul_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _),
    rate_cast, powerCutoff]

theorem deadline_room {n K M : ℕ} (hn : 20 ≤ Nat.clog 2 n)
    (hk : K ≤ n) (hm : M ≤ 2*n^2) :
    (rate n)^2*K*M < 2^(800*Nat.clog 2 n) := by
  have hroot : (rate n)^2*K*M ≤ (deadline n K M)^2 :=
    (Electrical.ceilRoot_le _ _).mp le_rfl
  have hcap : deadline n K M < 2^(400*Nat.clog 2 n) := by
    rw [deadline_eq]
    exact powerCutoff_bits hn hk hm
  calc
    _ ≤ (deadline n K M)^2 := hroot
    _ < (2^(400*Nat.clog 2 n))^2 := Nat.pow_lt_pow_left hcap (by decide)
    _ = _ := by rw [← pow_mul]; congr 1; omega

end PathPrinting.Forest.Arbor
