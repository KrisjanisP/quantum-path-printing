module

public import PathPrinting.WireHadamard

@[expose] public section
noncomputable section
namespace PathPrinting.Physical

open Comparison
open scoped BigOperators

theorem serialH_twice (p : ℕ) (x : Fin (2^p) → ℝ) :
    serialH p (serialH p x) = x := by
  funext i
  simp only [serialH_eq, spread, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul, hadamard_orthogonal]
  simp

def flat (p : ℕ) := 1 / Real.sqrt ((2:ℝ)^p)

theorem serialH_origin (p : ℕ) (x : Fin (2^p) → ℝ) :
    serialH p x 0 = ∑ i, flat p * x i := by
  simp [serialH_eq, spread, smul_eq_mul, hadamard_zero_row, flat]

def lower (p : ℕ) (x : Fin (2^p) → ℝ) (s : ℝ) :=
  fun i => x i - if i = 0 then s else 0

theorem serialH_lower (p : ℕ) (x : Fin (2^p) → ℝ) (s : ℝ)
    (i : Fin (2^p)) : serialH p (lower p (serialH p x) s) i = x i - flat p * s := by
  have h := congrFun (serialH_twice p x) i
  simp only [serialH_eq, spread, smul_eq_mul] at h ⊢
  simp only [lower, spread, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  rw [h]
  simp [hadamard_zero_col, flat]

end PathPrinting.Physical
