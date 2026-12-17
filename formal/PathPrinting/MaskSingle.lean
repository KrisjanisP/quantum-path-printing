module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin

open scoped BigOperators

variable {Ω I J : Type} [Fintype Ω] [DecidableEq I] [DecidableEq J]
variable {X : Ω → I → ℝ} {p E : ℝ}

/-- A factor whose image occurs only once controls the centered product,
even when the other factors repeat. -/
theorem single_le (hx : ∀ ω i, X ω i = 0 ∨ X ω i = 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (he : 0 ≤ E)
    (hm : ∀ s : Finset I,
      |(∑ ω, ∏ i ∈ s, X ω i) - (Fintype.card Ω : ℝ) * p ^ s.card| ≤ E)
    (f : J → I) (s : Finset J) (j : J) (hj : j ∈ s)
    (hu : ∀ i ∈ s, f i = f j → i = j) :
    |∑ ω, ∏ i ∈ s, (X ω (f i) - p)| ≤ (2 : ℝ) ^ s.card * E := by
  have hprod (ω : Ω) (t : Finset J) :
      (∏ i ∈ t, X ω (f i)) = ∏ a ∈ t.image f, X ω a := by
    by_cases hz : ∃ i ∈ t, X ω (f i) = 0
    · obtain ⟨i, hi, hzero⟩ := hz
      rw [Finset.prod_eq_zero hi hzero,
        Finset.prod_eq_zero (Finset.mem_image_of_mem f hi) hzero]
    · have hone (i : J) (hi : i ∈ t) : X ω (f i) = 1 :=
        (hx ω (f i)).resolve_left fun h => hz ⟨i, hi, h⟩
      rw [Finset.prod_eq_one hone, Finset.prod_eq_one]
      intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      exact hone i hi
  let r := s.erase j
  let c (t : Finset J) : ℝ := ∏ i ∈ r \ t, -p
  let A (t : Finset J) (ω : Ω) : ℝ := (X ω (f j) - p) * ∏ i ∈ t, X ω (f i)
  have hc (t : Finset J) : |c t| ≤ 1 := by
    change |(∏ i ∈ r \ t, -p)| ≤ 1
    rw [Finset.prod_const, abs_pow, abs_neg, abs_of_nonneg hp.1]
    exact pow_le_one₀ hp.1 hp.2
  have hinner (t : Finset J) (ht : t ∈ r.powerset) : |∑ ω, A t ω| ≤ 2 * E := by
    let u := t.image f
    have huj : f j ∉ u := by
      intro h
      obtain ⟨i, hi, hfi⟩ := Finset.mem_image.mp h
      have hir := Finset.mem_erase.mp (Finset.mem_powerset.mp ht hi)
      exact hir.1 (hu i hir.2 hfi)
    let M (v : Finset I) : ℝ := ∑ ω, ∏ i ∈ v, X ω i
    let D (v : Finset I) : ℝ := M v - (Fintype.card Ω : ℝ) * p ^ v.card
    have hD (v : Finset I) : |D v| ≤ E := hm v
    have hsum : (∑ ω, A t ω) = M (insert (f j) u) - p * M u := by
      unfold M
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      dsimp [A]
      rw [hprod ω t, Finset.prod_insert huj]
      exact sub_mul _ _ _
    have hcancel : M (insert (f j) u) - p * M u = D (insert (f j) u) - p * D u := by
      unfold D
      rw [Finset.card_insert_of_notMem huj, pow_succ]
      ring
    rw [hsum, hcancel]
    calc
      _ ≤ |D (insert (f j) u)| + p * |D u| := by
        simpa only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg hp.1] using
          abs_sub_le (D (insert (f j) u)) 0 (p * D u)
      _ ≤ E + E := add_le_add (hD _) ((mul_le_of_le_one_left (abs_nonneg _) hp.2).trans (hD _))
      _ = 2 * E := (two_mul E).symm
  have hpoint (ω : Ω) :
      (∏ i ∈ s, (X ω (f i) - p)) = ∑ t ∈ r.powerset, c t * A t ω := by
    calc
      _ = (X ω (f j) - p) * ∏ i ∈ r, (X ω (f i) + (-p)) := by
        simpa only [r, sub_eq_add_neg] using
          (Finset.mul_prod_erase s (fun i => X ω (f i) - p) hj).symm
      _ = _ := by
        rw [Finset.prod_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp [c, A]
        ring
  have hexpand : (∑ ω, ∏ i ∈ s, (X ω (f i) - p)) =
      ∑ t ∈ r.powerset, c t * ∑ ω, A t ω := by
    simp_rw [hpoint]
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  rw [hexpand]
  calc
    _ ≤ ∑ t ∈ r.powerset, |c t * ∑ ω, A t ω| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ r.powerset, 2 * E := by
      refine Finset.sum_le_sum fun t ht => ?_
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hinner t ht) (abs_nonneg _)).trans
        (mul_le_of_le_one_left (mul_nonneg (by simp) he) (hc t))
    _ = (2 : ℝ) ^ s.card * E := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat,
        ← Finset.card_erase_add_one hj, pow_succ]
      ring

end PathPrinting.Blocks.Thin
