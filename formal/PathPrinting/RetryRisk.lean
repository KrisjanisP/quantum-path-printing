module

public import PathPrinting.Fees

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

theorem retry_risk {n N L k T a : ℕ} (hn : 2 ≤ n) (hN : N ≤ 4*n)
    (hL : L ≤ n^2) (hk : k ≤ n^2) (ht : T ≤ 8*n) :
    ((k+1:ℕ):ℝ)*(((2*(N^12*T)+1:ℕ):ℝ)*
      (((L*(N^16+1)+L*N^16:ℕ):ℝ)+5)*(1/(n:ℝ)^(a+128))) ≤
      1/(n:ℝ)^a := by
  have hn1 : 1 ≤ n := by omega
  have hp (i j : ℕ) (h : i ≤ j) : n^i ≤ n^j :=
    Nat.pow_le_pow_right hn1 h
  have hs {x y i : ℕ} (hx : x ≤ n^i) (hy : y ≤ n^i) :
      x+y ≤ n^(i+1) := by
    rw [pow_succ]
    nlinarith
  have hN3 : N ≤ n^3 := by
    have : 4*n ≤ n^3 := by nlinarith [sq_nonneg (n-2 : ℝ)]
    omega
  have hT4 : T ≤ n^4 := by
    have : 8*n ≤ n^4 := by nlinarith
    omega
  have hk3 : k+1 ≤ n^3 := by nlinarith
  have hN12 : N^12 ≤ n^36 := by
    calc
      N^12 ≤ (n^3)^12 := Nat.pow_le_pow_left hN3 _
      _ = n^36 := by rw [← pow_mul]
  have hN16 : N^16 ≤ n^48 := by
    calc
      N^16 ≤ (n^3)^16 := Nat.pow_le_pow_left hN3 _
      _ = n^48 := by rw [← pow_mul]
  have hmid : N^12*T ≤ n^40 := by
    calc
      N^12*T ≤ n^36*n^4 := Nat.mul_le_mul hN12 hT4
      _ = n^40 := by rw [← pow_add]
  have hmid' : 2*(N^12*T)+1 ≤ n^42 := by
    have h := hs hmid hmid
    have h' : N^12*T + N^12*T ≤ n^41 := by simpa using h
    have h'' := hs h' (show 1 ≤ n^41 by exact hp 0 41 (by omega))
    simpa [two_mul] using h''
  have hplus : N^16+1 ≤ n^49 := by
    have h := hs hN16 (show 1 ≤ n^48 by exact hp 0 48 (by omega))
    simpa using h
  have hleft : L*(N^16+1) ≤ n^51 := by
    calc
      L*(N^16+1) ≤ n^2*n^49 := Nat.mul_le_mul hL hplus
      _ = n^51 := by rw [← pow_add]
  have hright : L*N^16 ≤ n^51 := by
    calc
      L*N^16 ≤ n^2*n^48 := Nat.mul_le_mul hL hN16
      _ ≤ n^51 := by rw [← pow_add]; exact hp 50 51 (by omega)
  have hlast : L*(N^16+1)+L*N^16+5 ≤ n^54 := by
    have h : L*(N^16+1)+L*N^16 ≤ n^52 := by simpa using hs hleft hright
    have h5 : 5 ≤ n^52 := by
      have hbase : 5 ≤ n^3 := by nlinarith
      exact hbase.trans (hp 3 52 (by omega))
    have h' : L*(N^16+1)+L*N^16+5 ≤ n^53 := by simpa using hs h h5
    exact h'.trans (hp 53 54 (by omega))
  have hprod : (k+1)*(2*(N^12*T)+1)*(L*(N^16+1)+L*N^16+5) ≤ n^128 := by
    calc
      _ ≤ n^3*n^42*n^54 := Nat.mul_le_mul (Nat.mul_le_mul hk3 hmid') hlast
      _ = n^99 := by rw [← pow_add, ← pow_add]
      _ ≤ n^128 := hp 99 128 (by omega)
  have hr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hc : (((k+1)*(2*(N^12*T)+1)*(L*(N^16+1)+L*N^16+5) : ℕ) : ℝ) ≤
      (n:ℝ)^128 := by exact_mod_cast hprod
  push_cast at hc
  rw [pow_add]
  have hd : (0:ℝ) < (n:ℝ)^a * (n:ℝ)^128 := mul_pos (pow_pos hr _) (pow_pos hr _)
  convert (div_le_div_of_nonneg_right hc (le_of_lt hd)) using 1 <;>
    push_cast <;> field_simp

end PathPrinting.Forest
