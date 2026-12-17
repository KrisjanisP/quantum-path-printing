module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace PathPrinting.Geometric

variable {R : Type*} [Ring R] [Algebra ℝ R]

def weightedSum (z : ℝ) (U : R) (n : ℕ) : R :=
  ∑ j ∈ Finset.range n, z^j • U^j

def scalarSum (z : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, z^j

noncomputable def orderedProduct (z : ℝ) (U : R) : ℕ → R
  | 0 => 1
  | k+1 => orderedProduct z U k *
      ((1 + z^(2^k))⁻¹ • (1 + z^(2^k) • U^(2^k)))

theorem weightedSum_double (z : ℝ) (U : R) (n : ℕ) :
    weightedSum z U (n+n) = weightedSum z U n * (1 + z^n • U^n) := by
  simp only [weightedSum, Finset.sum_range_add, pow_add, mul_one,
    Finset.sum_mul, mul_add, smul_mul_smul_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [mul_comm (z^n) (z^j), ← pow_add U n j, ← pow_add U j n, Nat.add_comm n j]

theorem scalarSum_double (z : ℝ) (n : ℕ) :
    scalarSum z (n+n) = scalarSum z n * (1 + z^n) := by
  simp only [scalarSum, Finset.sum_range_add, pow_add, Finset.sum_mul, mul_add, mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact mul_comm _ _

theorem scalarSum_pos (z : ℝ) (hz : 0 ≤ z) (n : ℕ) (hn : 0 < n) :
    0 < scalarSum z n := by
  apply Finset.sum_pos' (fun j _ => pow_nonneg hz j)
  exact ⟨0, Finset.mem_range.mpr hn, by simp⟩

theorem orderedProduct_eq (z : ℝ) (_hz : 0 ≤ z) (U : R) (k : ℕ) :
    orderedProduct z U k = (scalarSum z (2^k))⁻¹ • weightedSum z U (2^k) := by
  induction k with
  | zero => simp [orderedProduct, scalarSum, weightedSum]
  | succ k ih =>
    have hp : (2 : ℕ)^(k+1) = 2^k + 2^k := by simp [pow_succ, Nat.mul_two]
    rw [orderedProduct, ih, hp, weightedSum_double, scalarSum_double, mul_inv_rev]
    simp only [smul_mul_smul_comm]
    congr 1; ring

theorem scalarSum_eq_prod (z : ℝ) (k : ℕ) :
    scalarSum z (2^k) = ∏ i ∈ Finset.range k, (1 + z^(2^i)) := by
  induction k with
  | zero => simp [scalarSum]
  | succ k ih =>
    have hp : (2 : ℕ)^(k+1) = 2^k + 2^k := by simp [pow_succ, Nat.mul_two]
    rw [hp, scalarSum_double, ih, Finset.prod_range_succ]

theorem orderedProduct_real (z : ℝ) (hz : 0 ≤ z) (u : ℝ) (k : ℕ) :
    orderedProduct z u k = (scalarSum z (2^k))⁻¹ *
      ∑ j ∈ Finset.range (2^k), z^j * u^j := by
  simpa [weightedSum, smul_eq_mul] using orderedProduct_eq z hz u k

theorem factor_eq (z : ℝ) (hz : 0 ≤ z) (U : R) (i : ℕ) :
    (1 + z^(2^i))⁻¹ • (1 + z^(2^i) • U^(2^i)) =
      (1 - z^(2^i) / (1 + z^(2^i))) • (1 : R) +
        (z^(2^i) / (1 + z^(2^i))) • U^(2^i) := by
  have h : 1 + z^(2^i) ≠ 0 := by positivity
  rw [smul_add, smul_smul]
  congr 1
  · congr 1
    field_simp
    ring
  · congr 1
    field_simp

end PathPrinting.Geometric
