module

public import PathPrinting.OuterLength

@[expose] public section
namespace PathPrinting.Blocks.Triad
open Thin.Grid

def exponent (t : ℕ) := Nat.clog 3 (124*(t+20))

def padding (t : ℕ) := 3^exponent t/124 - 20

theorem padded (t : ℕ) :
    t ≤ padding t ∧ bits (padding t) ≤ 3*bits t ∧
      124*bits (padding t) ≤ 2*3^exponent t ∧
      2*3^exponent t ≤ 160*bits (padding t) := by
  have hl : 124*(t+20) ≤ 3^exponent t := Nat.le_pow_clog (by decide) _
  have ht : 1 < 124*(t+20) := by omega
  have he : 0 < exponent t := Nat.clog_pos (by decide) ht
  have hp : 3^(exponent t).pred < 124*(t+20) :=
    Nat.pow_pred_clog_lt_self (by decide) ht
  have hu : 3^exponent t < 3*(124*(t+20)) := by
    rw [← Nat.succ_pred_eq_of_pos he, pow_succ]
    omega
  unfold padding bits
  omega

theorem fits {m g h : ℕ} (hm : m ≤ 3*h) (hg : 4 ≤ g) (hu : g ≤ h) :
    m+g+2*(32*h/g+1)*(g+1)+g*(32*h/g+1) ≤ 124*h := by
  have hprod : g*(32*h/g) ≤ 32*h := Nat.mul_div_le _ _
  have hsmall : 4*(32*h/g) ≤ 32*h :=
    (Nat.mul_le_mul_right _ hg).trans hprod
  generalize 32*h/g = q at hprod hsmall ⊢
  nlinarith only [hm, hg, hu, hprod, hsmall]

end PathPrinting.Blocks.Triad
