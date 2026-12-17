module

public import PathPrinting.PortalPublic
public import PathPrinting.MaskTotal

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open Electrical Balls Portal Thin.Grid

variable {w n b k : ℕ} {P : Settings}

theorem failure_le (hw : w+1 ≤ 2^k) (hn : n ≤ 2^k) (hk : 5*k ≤ b)
    (hp : P.batchRisk ≤ 1/(2:ℝ)^(bits b)) :
    (n:ℝ)*((((b:ℝ)+1)*P.batchRisk + (P.batchRisk+2/(2:ℝ)^(bits b))) +
      Portal.hazard w (bits b) P) ≤ 1/(2:ℝ)^b := by
  let x : ℝ := 2^k
  let y : ℝ := 2^(b-k)
  let q : ℝ := 1/2^(bits b)
  have hwx : (w:ℝ)+1 ≤ x := by dsimp [x]; exact_mod_cast hw
  have hnx : (n:ℝ) ≤ x := by dsimp [x]; exact_mod_cast hn
  have hwidth : (Portal.width w:ℝ) ≤ 2*x := by
    unfold Portal.width
    push_cast
    linarith only [hwx]
  have htests : (Portal.tests w:ℝ) ≤ 4*x^3 := calc
    _ = 4*((w:ℝ)+1)^3 := by unfold Portal.tests Portal.width; push_cast; ring
    _ ≤ _ := by gcongr
  have htail : 1/(2:ℝ)^(20*bits b) ≤ q :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hlinear : (b:ℝ)+5 ≤ 8*y := by
    have hb : (b:ℝ) ≤ 2*((b-k:ℕ):ℝ) := by
      exact_mod_cast (show b ≤ 2*(b-k) by omega)
    have hy : ((b-k:ℕ):ℝ) ≤ y := by
      dsimp [y]
      exact_mod_cast (Nat.lt_two_pow_self (n := b-k)).le
    have hy₁ : 1 ≤ y := one_le_pow₀ (by norm_num)
    linarith only [hb, hy, hy₁]
  have hxy : x ≤ y := pow_le_pow_right₀ (by norm_num) (by omega)
  have hx₃y : x^3 ≤ y := by
    dsimp [x, y]
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hprod : x*y = (2:ℝ)^b := by
    dsimp [x, y]
    rw [← pow_add, show k+(b-k) = b by omega]
  have hcoeff : (b:ℝ)+5+8*x^3+2*x ≤ 18*y := by
    linarith only [hlinear, hxy, hx₃y]
  unfold Portal.hazard
  calc
    _ ≤ (n:ℝ)*(((b:ℝ)+1)*q + (q+2/(2:ℝ)^(bits b)) +
          (q+(4*x^3*(2/(2:ℝ)^(bits b)) + 2*x*q))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hp (by positivity)) (add_le_add hp le_rfl))
        (add_le_add hp (add_le_add
          (mul_le_mul_of_nonneg_right htests (by positivity))
          (mul_le_mul hwidth htail (by positivity) (by positivity))))
    _ = (n:ℝ)*((b:ℝ)+5+8*x^3+2*x)*q := by dsimp [q]; ring
    _ ≤ x*(18*y)*q := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hnx hcoeff (by positivity) (by positivity)) (by positivity)
    _ = (18/(2:ℝ)^40)*(1/(2:ℝ)^b) := by
      rw [show x*(18*y) = 18*(x*y) by ring, hprod]
      dsimp [q, bits]
      rw [show 2*b+40 = b+b+40 by omega, pow_add (2:ℝ) (b+b) 40, pow_add (2:ℝ) b b]
      field_simp
    _ ≤ 1/(2:ℝ)^b :=
      mul_le_of_le_one_left (by positivity) (by norm_num)

end PathPrinting.Blocks.Outer
