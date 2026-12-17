module

public import PathPrinting.TriadEval

@[expose] public section
namespace PathPrinting.Blocks.Triad

def layerPrice (k h d : ℕ) := 2*(d*price k (3*h))+(2*(d+1)+1)

def layerBits (k h d : ℕ) := 2*h+(rank k+(rank k+((3*h+1)+(d+((d+1)+1)))))

theorem sign_price {k h : ℕ} (hh : 1 ≤ h) (hr : rank k ≤ 160*h) :
    price k (3*h) ≤ 620000*h^3 := by
  have hr₂ := Nat.mul_le_mul hr hr
  have hh₃ : h ≤ h^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < h) (by decide : 1 ≤ 3)
  calc
    price k (3*h) ≤ 2*(160*h+(3*h)*(4*((160*h)*(160*h))))+1 := by
      unfold price
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add hr
        (Nat.mul_le_mul_left (3*h) (Nat.mul_le_mul_left 4 hr₂)))) 1
    _ = 614400*h^3+320*h+1 := by ring
    _ ≤ 620000*h^3 := by omega

theorem estimate {k h d : ℕ} (hh : 1 ≤ h) (hr : rank k ≤ 160*h) (hd : d ≤ h) :
    layerPrice k h d ≤ 2000000*h^4 ∧ layerBits k h d ≤ 340*h := by
  constructor
  · have hh₄ : h ≤ h^4 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < h) (by decide : 1 ≤ 4)
    calc
      layerPrice k h d ≤ 2*(h*(620000*h^3))+(2*(h+1)+1) := by
        unfold layerPrice
        exact Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hd (sign_price hh hr)))
          (by omega)
      _ = 1240000*h^4+2*h+3 := by ring
      _ ≤ 2000000*h^4 := by omega
  · unfold layerBits
    omega

end PathPrinting.Blocks.Triad
