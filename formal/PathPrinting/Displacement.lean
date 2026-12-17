module

public import PathPrinting.Chords
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
noncomputable section

namespace PathPrinting.SeedWalk

variable {u : ℕ}

theorem skew_cost (F : Torus u → ℂ) (k : ℕ) :
    (∑ p, ‖F (skew k p) - F p‖^2) ≤
      (k:ℝ)^2 * ∑ p, ‖F (skew 1 p) - F p‖^2 := by
  classical
  have hpoint (p : Torus u) :
      ‖F (skew k p) - F p‖^2 ≤
        (k : ℝ) * ∑ i ∈ Finset.range k, ‖F (skew 1 (skew i p)) - F (skew i p)‖^2 := by
    have ht : F (skew k p) - F p =
        ∑ i ∈ Finset.range k, (F (skew 1 (skew i p)) - F (skew i p)) := by
      simp_rw [← skew_add, Nat.add_comm 1]
      simpa only [skew, zero_smul, add_zero] using
        (Finset.sum_range_sub (fun i => F (skew i p)) k).symm
    rw [ht]
    have hn := norm_sum_le (Finset.range k)
      (fun i => F (skew 1 (skew i p)) - F (skew i p))
    have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k)
      (fun _ => (1 : ℝ)) (fun i => ‖F (skew 1 (skew i p)) - F (skew i p)‖)
    simp only [one_mul, one_pow, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one] at hs
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) hn 2) hs
  have hperm (i : ℕ) :
      (∑ p, ‖F (skew 1 (skew i p)) - F (skew i p)‖^2) =
        ∑ p, ‖F (skew 1 p) - F p‖^2 := by
    let e : Torus u ≃ Torus u := Equiv.ofBijective (skew i)
      ⟨skew_inj i, Finite.injective_iff_surjective.mp (skew_inj i)⟩
    exact e.sum_comp (fun p => ‖F (skew 1 p) - F p‖^2)
  calc
    _ ≤ ∑ p, (k : ℝ) * ∑ i ∈ Finset.range k,
        ‖F (skew 1 (skew i p)) - F (skew i p)‖^2 :=
      Finset.sum_le_sum (fun p _ => hpoint p)
    _ = (k : ℝ) * ∑ i ∈ Finset.range k,
        ∑ p, ‖F (skew 1 (skew i p)) - F (skew i p)‖^2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (k : ℝ)^2 * ∑ p, ‖F (skew 1 p) - F p‖^2 := by
      simp only [hperm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

end PathPrinting.SeedWalk
