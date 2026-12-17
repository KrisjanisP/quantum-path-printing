module

public import PathPrinting.Stride

@[expose] public section
namespace PathPrinting.SeedWalk

def count (n j a : ℕ) := 10 + (a+7)*((Nat.clog 2 n+j-1)/j)

theorem count_enough (n j a m : ℕ) (hj : 0 < j) (hn : 2^j ≤ n)
    (hm : 2*m ≤ (2^j)^3) :
    2*((m+1)*n^2+n)*n^a ≤ (2^j)^count n j a := by
  have hn2 : 2 ≤ n := by
    have h : 2^1 ≤ 2^j := Nat.pow_le_pow_right (by decide) hj
    omega
  have hcube : 2*m ≤ n^3 := hm.trans (Nat.pow_le_pow_left hn 3)
  have hcube2 : 2 ≤ n^3 := by nlinarith [sq_nonneg (n : ℤ)]
  have hm1 : m+1 ≤ n^3 := by omega
  have hn5 : n ≤ n^5 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < n) (show 1 ≤ 5 by decide)
  have hn2sq : 4 ≤ n^2 := by nlinarith
  have hfactor : (m+1)*n^2+n ≤ 2*n^5 := by
    calc
      _ ≤ n^3*n^2+n^5 := Nat.add_le_add (Nat.mul_le_mul_right _ hm1) hn5
      _ = _ := by ring
  have hlarge : 2*((m+1)*n^2+n) ≤ n^7 := by
    calc
      _ ≤ 2*(2*n^5) := Nat.mul_le_mul_left _ hfactor
      _ ≤ n^2*n^5 := by
        nlinarith [Nat.mul_le_mul_right (n^5) hn2sq]
      _ = _ := by ring
  have hceil : Nat.clog 2 n ≤ j*((Nat.clog 2 n+j-1)/j) := by
    have h := Nat.lt_mul_div_succ (Nat.clog 2 n+j-1) hj
    rw [Nat.mul_add, Nat.mul_one] at h
    omega
  calc
    _ ≤ n^7*n^a := Nat.mul_le_mul_right _ hlarge
    _ = n^(a+7) := by rw [← pow_add]; congr 1; omega
    _ ≤ (2^Nat.clog 2 n)^(a+7) :=
      Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) _
    _ = 2^((Nat.clog 2 n)*(a+7)) := by rw [pow_mul]
    _ ≤ 2^(j*((Nat.clog 2 n+j-1)/j)*(a+7)) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hceil)
    _ ≤ (2^j)^count n j a := by
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      unfold count
      nlinarith

theorem count_bits (n j a : ℕ) (hj : 0 < j) (hn : 2^j ≤ n) :
    4*spacing (2^j)*count n j a ≤
      4800000*(10+2*(a+7))*Nat.clog 2 n := by
  have hjc : j ≤ Nat.clog 2 n := by
    have h := Nat.clog_mono_right 2 hn
    simpa [Nat.clog_pow 2 j (by decide)] using h
  have hceil : j*((Nat.clog 2 n+j-1)/j) ≤ 2*Nat.clog 2 n := by
    have h := Nat.div_mul_le_self (Nat.clog 2 n+j-1) j
    rw [Nat.mul_comm] at h
    omega
  unfold spacing count
  rw [Nat.clog_pow 2 j (by decide)]
  nlinarith [Nat.mul_le_mul_left (a+7) hceil]

end PathPrinting.SeedWalk
