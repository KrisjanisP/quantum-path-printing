module

public import PathPrinting.Flow
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

noncomputable section
namespace PathPrinting.Wires
open scoped BigOperators

variable {V : Type*} [Fintype V]

/-- The degree-sum calculation; no graph or suppression theorem is assumed. -/
theorem high_degree_bound (deg : V → ℕ) (m w : ℕ)
    (hpos : ∀ v, 1 ≤ deg v)
    (hlow : (Finset.univ.filter fun v => deg v < 2).card ≤ 2)
    (hsum : ∑ v, deg v = 2 * m)
    (hrank : m + 1 ≤ Fintype.card V + w) :
    (Finset.univ.filter fun v => 3 ≤ deg v).card ≤ 2 * w := by
  classical
  let low := Finset.univ.filter fun v => deg v < 2
  let high := Finset.univ.filter fun v => 3 ≤ deg v
  have hpoint : ∀ v, 2 + (if v ∈ high then 1 else 0) ≤
      deg v + (if v ∈ low then 1 else 0) := by
    intro v
    simp only [high, low, Finset.mem_filter, Finset.mem_univ, true_and]
    split <;> split <;> have := hpos v <;> omega
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hpoint v)
  simp only [Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hs
  have hhi : (∑ v, if v ∈ high then 1 else 0) = high.card := by simp
  have hlo : (∑ v, if v ∈ low then 1 else 0) = low.card := by simp
  rw [hhi, hlo, hsum] at hs
  change low.card ≤ 2 at hlow
  change high.card ≤ 2 * w
  simp only [Nat.cast_id] at hs
  omega

/-- Counting the high-degree vertices and at most two additional terminals. -/
theorem kept_count_bound (high kept w : ℕ)
    (hh : high ≤ 2*w) (hk : kept ≤ high + 2) : kept ≤ 2*w + 2 := by omega

/-- Arithmetic for kept vertices and wire count, once the suppression bound is supplied. -/
theorem wire_count_bound (high kept wires w : ℕ)
    (hh : high ≤ 2*w) (hk : kept ≤ high + 2)
    (hw : wires + 1 ≤ kept + w) : wires ≤ 4*w + 8 := by omega

variable {I E : Type*} [Fintype I] [Fintype E]

/-- Energy bound for a supplied sign-compatible convex path decomposition. -/
theorem decomposition_energy (t : I → E → ℝ) (p : I → ℝ) (d : ℝ) (B : ℕ)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1)
    (hcross : ∀ i j e, 0 ≤ t i e * t j e)
    (hd : ∀ i, d ≤ Flow.energy (t i)) (hd0 : 0 ≤ d)
    (hcard : Fintype.card I ≤ B) :
    d ≤ (B : ℝ) * Flow.energy (fun e => ∑ i, p i * t i e) := by
  classical
  have hcoeff : (1 : ℝ) ≤ (B : ℝ) * ∑ i, (p i)^2 := by
    have hc := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := p)
    simp only [Finset.card_univ, hsum, one_pow] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
      (Finset.sum_nonneg fun i _ => sq_nonneg (p i)))
  have henergy : (∑ i, (p i)^2 * Flow.energy (t i)) ≤
      Flow.energy (fun e => ∑ i, p i * t i e) := by
    unfold Flow.energy
    calc
      _ = ∑ e, ∑ i, (p i * t i e)^2 := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro e _
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro e _
        simp only [sq, Finset.sum_mul_sum]
        apply Finset.sum_le_sum
        intro i _
        apply Finset.single_le_sum (s := Finset.univ) (f := fun j => p i * t i e * (p j * t j e)) (a := i)
        · intro j _
          exact mul_nonneg (mul_nonneg (hp i) (hp j)) (hcross i j e) |>.trans_eq (by ring)
        · exact Finset.mem_univ i
  have hmin : d * ∑ i, (p i)^2 ≤ ∑ i, (p i)^2 * Flow.energy (t i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    nlinarith [mul_nonneg (sq_nonneg (p i)) (sub_nonneg.mpr (hd i))]
  nlinarith [mul_nonneg (Nat.cast_nonneg B : (0 : ℝ) ≤ B) (sub_nonneg.mpr (hmin.trans henergy)),
    mul_nonneg hd0 (sub_nonneg.mpr hcoeff)]

/-- Add independently established block bounds in series. -/
theorem series_bound {J : Type*} (s : Finset J) (d energy : J → ℝ) (B : ℝ)
    (h : ∀ j ∈ s, d j ≤ B * energy j) :
    (∑ j ∈ s, d j) ≤ B * ∑ j ∈ s, energy j := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum h

end PathPrinting.Wires
