module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin

open scoped BigOperators
open Polynomial

variable {F I : Type} [Field F]

/-- The sign at index `i` for the seed `(x, y)`. -/
def bitSign (χ : F → ℝ) (idx : I → ℕ) (z : F × F) (i : I) : ℝ :=
  χ (z.1 * z.2 ^ idx i)

/-- The unnormalized sign correlation on a nonempty mask is nonnegative
and bounded by the degree bound times the field size. -/
theorem maskBias [Fintype F] [DecidableEq I] (χ : F → ℝ) (hzero : χ 0 = 1)
    (hadd : ∀ a b, χ (a + b) = χ a * χ b) (hneg : ∃ t, χ t = -1)
    (idx : I → ℕ) (hinj : Function.Injective idx) {m : ℕ} (hidx : ∀ i, idx i < m)
    (s : Finset I) (hs : s.Nonempty) :
    0 ≤ (∑ z : F × F, ∏ i ∈ s, χ (z.1 * z.2 ^ idx i)) ∧
      (∑ z : F × F, ∏ i ∈ s, χ (z.1 * z.2 ^ idx i)) ≤ (m : ℝ) * Fintype.card F := by
  classical
  change 0 ≤ (∑ z : F × F, ∏ i ∈ s, bitSign χ idx z i) ∧
    (∑ z : F × F, ∏ i ∈ s, bitSign χ idx z i) ≤ (m : ℝ) * Fintype.card F
  let p : F[X] := ∑ i ∈ s, X ^ idx i
  have heval (y : F) : p.eval y = ∑ i ∈ s, y ^ idx i := by
    simp [p, eval_finsetSum]
  obtain ⟨j, hj⟩ := hs
  have hcoeff : p.coeff (idx j) = 1 := by
    simp only [p, finsetSum_coeff]
    rw [Finset.sum_eq_single j, coeff_X_pow_self]
    · intro i _ hij
      exact (coeff_X_pow _ _).trans (ite_eq_right (hinj.ne hij.symm))
    · exact fun hn => (hn hj).elim
  have hp : p ≠ 0 := by
    intro h
    rw [h, coeff_zero] at hcoeff
    exact zero_ne_one hcoeff
  have hdegree : p.natDegree ≤ m := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_X_pow_le _).trans (hidx i).le
  have hprod (u : Finset I) (f : I → F) : (∏ i ∈ u, χ (f i)) = χ (∑ i ∈ u, f i) := by
    induction u using Finset.induction_on with
    | empty => simp [hzero]
    | insert i u hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, hadd]
  have hsign (x y : F) : (∏ i ∈ s, bitSign χ idx (x, y) i) = χ (x * p.eval y) := by
    simpa only [bitSign, heval, Finset.mul_sum] using hprod s (fun i => x * y ^ idx i)
  obtain ⟨t, ht⟩ := hneg
  have hsum (a : F) : (∑ x : F, χ (x * a)) = if a = 0 then (Fintype.card F : ℝ) else 0 := by
    by_cases ha : a = 0
    · simp [ha, hzero]
    · rw [ite_eq_right ha]
      have hshift : (∑ x : F, χ ((x + t / a) * a)) = ∑ x : F, χ (x * a) :=
        Equiv.sum_comp (Equiv.addRight (t / a)) (fun x : F => χ (x * a))
      simp only [add_mul, div_mul_cancel₀ _ ha, hadd, ht, mul_neg_one, Finset.sum_neg_distrib]
        at hshift
      linarith
  let roots : Finset F := Finset.univ.filter fun y => p.eval y = 0
  have hcard : roots.card ≤ m := by
    refine (card_le_degree_of_subset_roots (p := p) (Z := roots) fun y hy => ?_).trans hdegree
    exact (mem_roots hp).mpr (Finset.mem_filter.mp (Finset.mem_def.mpr hy)).2
  have htotal : (∑ z : F × F, ∏ i ∈ s, bitSign χ idx z i) =
      (roots.card : ℝ) * Fintype.card F := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [hsign, hsum]
    rw [← Finset.sum_filter]
    simp [roots, nsmul_eq_mul]
  rw [htotal]
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (Nat.cast_nonneg _)⟩

end PathPrinting.Blocks.Thin
