module

public import PathPrinting.Cuts
public import Mathlib.Data.Nat.Log

@[expose] public section
namespace PathPrinting.Forest

def scale (b j i : ℕ) : ℕ := 2^(b-j*i)

theorem scale_spec (b j r : ℕ) (hj : 0 < j) (hr : b ≤ r) :
    scale b j 0 = 2^b ∧
    (∀ i, scale b j i ∣ 2^r) ∧
    (∀ i, scale b j (i+1) = max 1 (scale b j i / 2^j)) ∧
    (∀ i, scale b j i ≤ 2^j * scale b j (i+1)) ∧
    scale b j ((b+j-1)/j) = 1 := by
  have hstep (i : ℕ) : b - j * (i+1) = (b-j*i)-j := by
    rw [Nat.mul_add, Nat.mul_one, Nat.sub_sub]
  have hrec (i : ℕ) : scale b j (i+1) = max 1 (scale b j i / 2^j) := by
    unfold scale
    rw [hstep]
    by_cases h : j ≤ b-j*i
    · rw [Nat.pow_div h (by decide)]
      rw [max_eq_right (Nat.one_le_pow _ 2 (by decide))]
    · have hlt : 2^(b-j*i) < 2^j := by
        exact Nat.pow_lt_pow_right (by decide) (by omega)
      rw [Nat.div_eq_of_lt hlt]
      have : b-j*i-j = 0 := by omega
      simp [this]
  refine ⟨by simp [scale], ?_, hrec, ?_, ?_⟩
  · intro i
    exact Nat.pow_dvd_pow 2 (by omega)
  · intro i
    unfold scale
    rw [hstep]
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · unfold scale
    have h := Nat.lt_mul_div_succ (b+j-1) hj
    rw [Nat.mul_add, Nat.mul_one] at h
    have he : b - j * ((b+j-1)/j) = 0 := by omega
    simp [he]

theorem scale_depth (b j : ℕ) (hj : 0 < j) (hb : 2*b ≤ (2^j)^3) :
    2*((b+j-1)/j) ≤ (2^j)^3 := by
  have h : (b+j-1)/j ≤ b := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul hj).2
    have hbj : b ≤ b*j := by
      simpa using Nat.mul_le_mul_left b hj
    rw [Nat.succ_mul]
    omega
  omega

end PathPrinting.Forest
