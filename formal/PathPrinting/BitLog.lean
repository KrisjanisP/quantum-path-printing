module

public import PathPrinting.BitPrice

@[expose] public section
namespace PathPrinting.Bits

def charge (b k : ℕ) := k * stagePrice b k
def space (b : ℕ) := 2*(7*width b)
def price (b k : ℕ) := 7*width b + charge b k

theorem charge_le {b k : ℕ} :
    charge b k ≤ k * ((k+4)*(2*b+8)^2) * (7*(2*b+2)) := by
  have h : 2 ≤ (2*b+8)^2 := by
    have := Nat.pow_le_pow_left (show 2 ≤ 2*b+8 by omega) 2
    omega
  unfold charge stagePrice stageDepth roundDepth width
  have h' : (k+2)*(2*b+2+6)^2+2 ≤ (k+4)*(2*b+8)^2 := by
    nlinarith
  simpa only [Nat.mul_assoc] using
    Nat.mul_le_mul_right (7*(2*b+2)) (Nat.mul_le_mul_left k h')

theorem log_cost {b k u : ℕ} (hu : 20 ≤ u) (hb : b ≤ 33*u)
    (hk : k ≤ 32*u) : space b ≤ 938*u ∧ price b k ≤ 10^10*u^5 := by
  have hw : 2*b+2 ≤ 67*u := by omega
  have hd : 2*b+8 ≤ 68*u := by omega
  have hi : k+4 ≤ 33*u := by omega
  constructor
  · unfold space width
    omega
  · have hc : charge b k ≤ 2290100736*u^5 := by
      calc
        charge b k ≤ k * ((k+4)*(2*b+8)^2) * (7*(2*b+2)) := charge_le
        _ ≤ (32*u) * ((33*u)*(68*u)^2) * (7*(67*u)) :=
          Nat.mul_le_mul
            (Nat.mul_le_mul hk (Nat.mul_le_mul hi (Nat.pow_le_pow_left hd 2)))
            (Nat.mul_le_mul_left 7 hw)
        _ = 2290100736*u^5 := by ring
    have hp : u ≤ u^5 := Nat.le_self_pow (by decide) u
    unfold price width
    omega

end PathPrinting.Bits
