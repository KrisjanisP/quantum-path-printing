module

public import PathPrinting.MaskTotal

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open Thin Thin.Grid Electrical

def reach (n w b : ℕ) := up (2*(grid n w 1 b).radius)

private theorem limit_mul (l a w X d J : ℕ) :
    limit l a w (X*J) (d*J) = limit l a w X d*J := by
  unfold limit span
  ring

private theorem up_mul_le (m J : ℕ) (hj : 1 ≤ J) :
    up (m*J) ≤ 2*up m*J := by
  by_cases hm : m = 0
  · subst m
    rw [zero_mul]
    exact (Nat.le_mul_of_pos_right _ hj).trans
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide)))
  · calc
      up (m*J) ≤ 2*(m*J) := up_le (Nat.mul_pos (Nat.pos_of_ne_zero hm) hj)
      _ ≤ 2*(up m*J) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (le_up m))
      _ = 2*up m*J := (Nat.mul_assoc _ _ _).symm

private theorem radius_update (c : Grid) (J : ℕ) (hj : 1 ≤ J) :
    ({ c with J := J } : Grid).radius ≤ 2*({ c with J := 1 } : Grid).radius*J := by
  let cJ := { c with J := J }
  let c₁ := { c with J := 1 }
  change cJ.radius ≤ 2*c₁.radius*J
  have hL : cJ.L = c₁.L*J := by
    change c.factor*J = (c.factor*1)*J
    rw [Nat.mul_one]
  have hK : cJ.K = c₁.K*J := by
    change up ((c.w+1)*256)*cJ.L = (up ((c.w+1)*256)*c₁.L)*J
    rw [hL,Nat.mul_assoc]
  have hX : cJ.X = c₁.X*J := by
    change 2*(32*J) = (2*(32*1))*J
    rw [Nat.mul_one,Nat.mul_assoc]
  have hY : cJ.Y = c₁.Y*J := by
    change cJ.X*(2*c.V) = (c₁.X*(2*c.V))*J
    rw [hX]
    ac_rfl
  have hR : cJ.R = c₁.R*J := by
    change limit (2*c.cap) c.a c.w cJ.Y ((c.w+1)*(2*cJ.K)) =
      limit (2*c.cap) c.a c.w c₁.Y ((c.w+1)*(2*c₁.K))*J
    rw [hY,hK,show (c.w+1)*(2*(c₁.K*J)) = ((c.w+1)*(2*c₁.K))*J by ac_rfl,limit_mul]
  have hH : cJ.H ≤ 2*c₁.H*J := by
    change up (cJ.R+limit (2*c.cap) c.a c.w cJ.Y (cJ.L+cJ.R)) ≤
      2*up (c₁.R+limit (2*c.cap) c.a c.w c₁.Y (c₁.L+c₁.R))*J
    rw [hY,hL,hR,← Nat.add_mul c₁.L c₁.R J,limit_mul,← Nat.add_mul]
    exact up_mul_le _ _ hj
  let s := 128*c₁.L+c₁.K+(c₁.L+c₁.L+c₁.R)
  have hr₁ : c₁.radius = s+c₁.H := by simp only [radius,s,Nat.add_assoc]
  have hrJ : cJ.radius = s*J+cJ.H := by
    rw [radius,hL,hK,hR]
    dsimp only [s]
    ring
  rw [hrJ,hr₁]
  calc
    s*J+cJ.H ≤ 2*s*J+2*c₁.H*J := Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide))) hH
    _ = 2*(s+c₁.H)*J := by ring

theorem reach_le (n w b J : ℕ) (hj : 1 ≤ J) :
    (grid n w J b).radius ≤ reach n w b * J := by
  exact (radius_update (grid n w 1 b) J hj).trans (Nat.mul_le_mul_right _ (le_up _))

theorem reach_binary {J : ℕ} (hj : BinaryHeight J) (n w b : ℕ) :
    BinaryHeight (reach n w b * J) :=
  hj.scale _

end PathPrinting.Blocks.Outer
