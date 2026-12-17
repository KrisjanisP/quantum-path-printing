module

public import PathPrinting.MaskTail

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin

/-- The slack is uniform over all observation times up to l. -/
def slack (l a : ℕ) := 4*l*a

variable {r ν : ℝ} {a l : ℕ}

private theorem drift {x y z i A : ℝ}
    (hr : r ∈ Set.Icc (1/2:ℝ) 1) (hv : 0 ≤ ν) (ha : 0 ≤ A)
    (hi : 0 ≤ i) (hz : 0 ≤ z) (hl : 8*i*ν ≤ 1)
    (h : |x-z| ≤ 2*i*A+4*i*ν*z) (hy : |y-r*x| ≤ A+ν*x) :
    |y-r*z| ≤ 2*(i+1)*A+4*(i+1)*ν*(r*z) := by
  have hr' : 0 ≤ r := by linarith [hr.1]
  have hx : ν*x ≤ A + 4*ν*(r*z) := by
    have h₁ : x ≤ 2*i*A+2*z := by
      linarith [(abs_sub_le_iff.mp h).1,mul_le_mul_of_nonneg_right hl hz]
    apply (mul_le_mul_of_nonneg_left h₁ hv).trans
    linarith [mul_le_mul_of_nonneg_right hl ha,
      mul_le_mul_of_nonneg_right hr.1 (mul_nonneg hv hz)]
  calc
    _ ≤ |y-r*x| + |r*x-r*z| := abs_sub_le _ _ _
    _ = |y-r*x| + r*|x-z| := by rw [← mul_sub,abs_mul,abs_of_nonneg hr']
    _ ≤ A+ν*x + r*(2*i*A+4*i*ν*z) := add_le_add hy (mul_le_mul_of_nonneg_left h hr')
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hr.2 (mul_nonneg hi ha)]

/-- A per-step additive allowance a and relative error ν suffice for
two-sided geometric thinning, even at very small expected counts. -/
theorem decay (hr : r ∈ Set.Icc (1/2:ℝ) 1) (hv : 0 ≤ ν) (hl : 8*l*ν ≤ 1)
    (m : ℕ → ℕ) (step : ∀ j < l, |(m (j+1):ℝ)-r*m j| ≤ a+ν*m j) :
    ∀ j ≤ l, (m j:ℝ) ≤ slack l a + 2*r^j*m 0 ∧
      r^j*m 0 ≤ (slack l a:ℝ) + 2*m j := by
  have hr' : 0 ≤ r := by linarith [hr.1]
  have ht (j : ℕ) (hj : j ≤ l) : 8*(j:ℝ)*ν ≤ 1 :=
    le_trans (by gcongr) hl
  have he (j : ℕ) (hj : j ≤ l) :
      |(m j:ℝ) - r^j*m 0| ≤ 2*j*(a:ℝ) + 4*j*ν*(r^j*m 0) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ,pow_succ',mul_assoc]
      exact drift hr hv (by positivity) (by positivity) (by positivity)
        (ht j (by omega)) (ih (by omega)) (step j hj)
  intro j hj
  obtain ⟨hu,hd⟩ := abs_sub_le_iff.mp (he j hj)
  have h₁ := mul_le_mul_of_nonneg_right (ht j hj) (show 0 ≤ r^j*m 0 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hj)
    (Nat.cast_nonneg (α := ℝ) a)
  unfold slack
  push_cast
  constructor <;> linarith [show 0 ≤ r^j*m 0 by positivity]

end PathPrinting.Blocks.Thin
