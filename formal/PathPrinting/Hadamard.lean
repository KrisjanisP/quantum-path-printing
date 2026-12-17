module

public import PathPrinting.Comparison
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace PathPrinting.Comparison

open scoped BigOperators

/-- Split the leading bit from the remaining `b` bits. -/
def splitBits (b : ℕ) : Fin (2^(b+1)) ≃ Fin 2 × Fin (2^b) :=
  (finCongr (pow_succ' 2 b)).trans finProdFinEquiv.symm

lemma splitBits_zero (b : ℕ) : splitBits b 0 = (0, 0) := by
  apply (finProdFinEquiv : Fin 2 × Fin (2^b) ≃ Fin (2 * 2^b)).injective
  simp [splitBits, finProdFinEquiv]

noncomputable def hadamardBit (i j : Fin 2) : ℝ :=
  (if i = 1 ∧ j = 1 then -1 else 1) / Real.sqrt 2

/-- The normalized tensor power of the one-bit Hadamard matrix. -/
noncomputable def hadamard : (b : ℕ) → Fin (2^b) → Fin (2^b) → ℝ
  | 0, _, _ => 1
  | b+1, i, j => hadamardBit (splitBits b i).1 (splitBits b j).1 *
      hadamard b (splitBits b i).2 (splitBits b j).2

lemma hadamardBit_symm (i j : Fin 2) : hadamardBit i j = hadamardBit j i := by
  simp [hadamardBit, and_comm]

lemma hadamard_symm (b : ℕ) (i j : Fin (2^b)) : hadamard b i j = hadamard b j i := by
  induction b with
  | zero => rfl
  | succ b ih => simp only [hadamard, hadamardBit_symm, ih]

lemma hadamard_zero_row (b : ℕ) (j : Fin (2^b)) :
    hadamard b 0 j = 1 / Real.sqrt ((2:ℝ)^b) := by
  induction b with
  | zero => simp [hadamard]
  | succ b ih =>
    simp only [hadamard, splitBits_zero, hadamardBit, Fin.isValue,
      Fin.zero_ne_one, false_and, ite_false, ih]
    rw [pow_succ', Real.sqrt_mul (by norm_num)]
    ring

lemma hadamard_zero_col (b : ℕ) (i : Fin (2^b)) :
    hadamard b i 0 = 1 / Real.sqrt ((2:ℝ)^b) := by
  rw [hadamard_symm, hadamard_zero_row]

lemma hadamardBit_orthogonal (i j : Fin 2) :
    ∑ k : Fin 2, hadamardBit i k * hadamardBit k j = if i = j then 1 else 0 := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two, hadamardBit] <;> field_simp <;> nlinarith

theorem hadamard_orthogonal (b : ℕ) (i j : Fin (2^b)) :
    ∑ k : Fin (2^b), hadamard b i k * hadamard b k j = if i = j then 1 else 0 := by
  induction b with
  | zero =>
    have hi : i = 0 := Fin.eq_zero i
    have hj : j = 0 := Fin.eq_zero j
    subst i; subst j
    simp [hadamard]
  | succ b ih =>
    let e := splitBits b
    rw [← e.symm.sum_comp (fun k => hadamard (b+1) i k * hadamard (b+1) k j)]
    rw [Fintype.sum_prod_type]
    simp only [hadamard, show ∀ p, splitBits b (e.symm p) = p from
      fun p => e.apply_symm_apply p]
    have he :
        (∑ p : Fin 2, ∑ q : Fin (2^b),
          (hadamardBit (e i).1 p * hadamard b (e i).2 q) *
          (hadamardBit p (e j).1 * hadamard b q (e j).2)) =
        (∑ p : Fin 2, hadamardBit (e i).1 p * hadamardBit p (e j).1) *
        (∑ q : Fin (2^b), hadamard b (e i).2 q * hadamard b q (e j).2) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q hq
      ring
    change (∑ p : Fin 2, ∑ q : Fin (2^b),
          (hadamardBit (e i).1 p * hadamard b (e i).2 q) *
          (hadamardBit p (e j).1 * hadamard b q (e j).2)) = _
    rw [he, hadamardBit_orthogonal, ih]
    by_cases h : i = j
    · subst j; simp
    · have hp : (e i).1 ≠ (e j).1 ∨ (e i).2 ≠ (e j).2 := by
        by_contra hn
        push Not at hn
        apply h
        apply e.injective
        exact Prod.ext hn.1 hn.2
      rcases hp with hp | hp <;> simp [h, hp]

theorem hadamard_dyadic_zero_block {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    (b k : ℕ) (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) (U : R) :
    mix (hadamard b)
        (gate (dyadicNumerator b z k) k U (mix (hadamard b) (blank : Fin (2^b) → R))) 0 =
      Geometric.mixtureFactor U (Geometric.dyadicWeight b z k) k :=
  dyadic_zero_block b k z hz hz1 U (hadamard b) (hadamard_zero_row b) (hadamard_zero_col b)

end PathPrinting.Comparison
