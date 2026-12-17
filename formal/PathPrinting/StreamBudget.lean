module

public import PathPrinting.PowerBits
public import PathPrinting.ClockWindow

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open SimpleGraph

/-- The first tick finds the scale. The suffix has enough fuel even
when every attempt reaches its last possible guard. -/
def streamFuel (n : ℕ) := 2^(60*Nat.clog 2 n)+1

theorem attempts_bits {k u : ℕ} (hk : k ≤ u^2) : k < 2^(2*u) := by
  rw [Nat.mul_comm,pow_mul]
  have hu : u < 2^u := Nat.lt_pow_self (by decide)
  exact hk.trans_lt (Nat.pow_lt_pow_left hu (by decide))

theorem budget_bits {f k u : ℕ} (hu : 20 ≤ u) (hf : f < 2^(50*u)) (hk : k ≤ u^2) :
    (f+2)*k+(f+1) ≤ 2^(60*u) := by
  have hf' : f+2 ≤ 2^(50*u+1) := by rw [pow_succ]; omega
  have hk' : k+1 ≤ 2^(2*u) := attempts_bits hk
  calc
    _ ≤ (f+2)*(k+1) := by rw [Nat.mul_succ]; omega
    _ ≤ 2^(50*u+1) * 2^(2*u) := Nat.mul_le_mul hf' hk'
    _ ≤ 2^(60*u) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

theorem streamFuel_bits {n : ℕ} (h : 20 ≤ Nat.clog 2 n) :
    streamFuel n < 2^(61*Nat.clog 2 n) := by
  have h' : 1 < 2^(60*Nat.clog 2 n) :=
    Nat.one_lt_pow (by omega) (by decide)
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 60*Nat.clog 2 n+1 ≤ 61*Nat.clog 2 n by omega))
  rw [streamFuel,pow_succ]
  omega

theorem scale_bits {n : ℕ} (h : 20 ≤ Nat.clog 2 n) :
    8*n < 2^(2*Nat.clog 2 n) := by
  have hn := Nat.le_pow_clog (by decide : 1 < 2) n
  have hx : 16 ≤ 2^Nat.clog 2 n := Nat.pow_le_pow_right (n := 2) (by decide)
    (show 4 ≤ Nat.clog 2 n by omega)
  rw [Nat.mul_comm 2 (Nat.clog 2 n),pow_mul]
  nlinarith

end PathPrinting.Forest
