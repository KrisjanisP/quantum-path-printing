module

public import PathPrinting.HashHits
public import PathPrinting.Spaced

@[expose] public section

namespace PathPrinting.Hash

open SeedWalk
open scoped BigOperators

variable {r : ℕ}

noncomputable def excess (X B : Finset (Bits r)) (t : ℝ) : Finset (Seed r) := by
  classical
  exact Finset.univ.filter fun s => t < hits X B s

private theorem excess_sum_bound (X B : Finset (Bits r)) (t a : ℝ)
    (ha : ∀ s ∈ excess X B t, a ≤ hits X B s) :
    ((excess X B t).card : ℝ) * a ≤ ∑ s : Seed r, hits X B s := by
  classical
  calc
    _ = ∑ _s ∈ excess X B t, a := by simp
    _ ≤ ∑ s ∈ excess X B t, hits X B s := Finset.sum_le_sum ha
    _ ≤ ∑ s : Seed r, hits X B s := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro s hs hn
      unfold hits
      positivity

theorem excess_bound (hr : 0 < r) (X B : Finset (Bits r)) (t : ℝ) (ht : 0 < t) :
    density (excess X B t) ≤ hitMean X B / t := by
  classical
  have hN : (0 : ℝ) < Fintype.card (Seed r) := by
    rw [seed_count_real r hr]
    positivity
  have h := excess_sum_bound X B t t (by
    intro s hs
    exact le_of_lt (Finset.mem_filter.mp hs).2)
  rw [sum_hits hr] at h
  unfold density
  apply (div_le_div_iff₀ hN ht).2
  simpa [mul_comm] using h

theorem nonzero_bound (hr : 0 < r) (X B : Finset (Bits r)) :
    density (excess X B 0) ≤ hitMean X B := by
  classical
  have hN : (0 : ℝ) < Fintype.card (Seed r) := by
    rw [seed_count_real r hr]
    positivity
  have h := excess_sum_bound X B 0 1 (by
    intro s hs
    have hp : 0 < hits X B s := (Finset.mem_filter.mp hs).2
    unfold hits at hp ⊢
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by exact_mod_cast ne_of_gt hp)))
  rw [sum_hits hr] at h
  unfold density
  apply (div_le_iff₀ hN).2
  simpa [mul_comm] using h

end PathPrinting.Hash
