module

public import PathPrinting.HashTail

@[expose] public section

namespace PathPrinting.Hash

open SeedWalk
open scoped BigOperators

variable {r : ℕ}

noncomputable def overload {m : ℕ} (X B : Fin m → Finset (Bits r)) (N : ℕ) :
    Finset (Seed r) := by
  classical
  exact Finset.univ.biUnion fun i => excess (X i) (B i) ((N:ℝ)^16)

theorem overload_bound {m : ℕ} (hr : 0 < r) (X B : Fin m → Finset (Bits r))
    (N : ℕ) (hN : 0 < N) (hm : 2*m ≤ N^3)
    (hmean : ∀ i, hitMean (X i) (B i) ≤ 2*(N:ℝ)^7) :
    density (overload X B N) ≤ 1 / (N:ℝ)^6 := by
  classical
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hcard : (0 : ℝ) < Fintype.card (Seed r) := by
    rw [seed_count_real r hr]
    positivity
  have hu : density (overload X B N) ≤
      ∑ i, density (excess (X i) (B i) ((N:ℝ)^16)) := by
    unfold density overload
    rw [← Finset.sum_div]
    apply div_le_div_of_nonneg_right _ (le_of_lt hcard)
    exact_mod_cast (Finset.card_biUnion_le :
      (Finset.univ.biUnion fun i : Fin m => excess (X i) (B i) ((N:ℝ)^16)).card ≤
        ∑ i, (excess (X i) (B i) ((N:ℝ)^16)).card)
  have hb : (∑ i, density (excess (X i) (B i) ((N:ℝ)^16))) ≤
      (m : ℝ) * (2*(N:ℝ)^7 / (N:ℝ)^16) := by
    calc
      _ ≤ ∑ i : Fin m, (2*(N:ℝ)^7 / (N:ℝ)^16) := by
        apply Finset.sum_le_sum
        intro i _
        exact (excess_bound hr (X i) (B i) _ (by positivity)).trans
          (div_le_div_of_nonneg_right (hmean i) (by positivity))
      _ = _ := by simp
  have hmreal : (2 : ℝ) * m ≤ (N:ℝ)^3 := by exact_mod_cast hm
  have hmul := mul_le_mul_of_nonneg_right hmreal (show 0 ≤ (N:ℝ)^7 by positivity)
  have hfinal : (m : ℝ) * (2*(N:ℝ)^7 / (N:ℝ)^16) ≤ 1 / (N:ℝ)^6 := by
    have hn : (N:ℝ) ≠ 0 := ne_of_gt hpos
    field_simp
    nlinarith [hmul]
  exact hu.trans (hb.trans hfinal)

end PathPrinting.Hash
