module

public import PathPrinting.OuterPoly

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer

def RatePow (X a : ℝ) (i : ℕ) := 0 ≤ a ∧ a ≤ X^i

theorem FitsPow.cast {X a i : ℕ} (h : FitsPow X a i) :
    RatePow (X:ℝ) a i :=
  ⟨by positivity,by exact_mod_cast (show a ≤ X^i from h)⟩

namespace RatePow
variable {X a c : ℝ} {i j : ℕ}

theorem one (ha : 0 ≤ a) (h : a ≤ X) : RatePow X a 1 :=
  ⟨ha,by rw [pow_one]; exact h⟩

theorem mul (ha : RatePow X a i) (hc : RatePow X c j) : RatePow X (a*c) (i+j) := by
  refine ⟨mul_nonneg ha.1 hc.1,?_⟩
  rw [pow_add]
  exact mul_le_mul ha.2 hc.2 hc.1 (ha.1.trans ha.2)

theorem pad (ha : RatePow X a i) (h : 2 ≤ X) (hij : i ≤ j) : RatePow X a j :=
  ⟨ha.1,ha.2.trans (pow_le_pow_right₀ (by linarith) hij)⟩

theorem add (ha : RatePow X a i) (hc : RatePow X c j) (h : 2 ≤ X) :
    RatePow X (a+c) (max i j+1) := by
  refine ⟨add_nonneg ha.1 hc.1,?_⟩
  rw [pow_succ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by have hx : 0 < X := by linarith
                                                      positivity))
  rw [mul_two]
  exact add_le_add (ha.pad h (le_max_left _ _)).2 (hc.pad h (le_max_right _ _)).2

theorem sqrt (ha : RatePow X a i) (h : 2 ≤ X) : RatePow X (Real.sqrt a) i := by
  have ht := one_le_pow₀ (n := i) (by linarith : 1 ≤ X)
  have hx := zero_le_one.trans ht
  exact ⟨Real.sqrt_nonneg _, (Real.sqrt_le_iff.mpr ⟨hx,ha.2.trans
    (by rw [pow_two]; exact le_mul_of_one_le_right hx ht)⟩)⟩

end RatePow
end PathPrinting.Blocks.Outer
