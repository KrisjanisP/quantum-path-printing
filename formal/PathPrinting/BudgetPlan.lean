module

public import PathPrinting.BudgetTen
public import PathPrinting.LightClock

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Ten
open Balls

variable {n : ℕ} {N a U γ η M ε : ℝ} {P : Fin 10 → Settings}

/-- The ten settings are chosen before the graph and before the
ordinary scale search. They share the original component mass cap. -/
structure Plan (P : Fin 10 → Settings) (n : ℕ) (N a U M ε : ℝ) : Prop where
  confidence : 0 < ε
  radius : 1 ≤ U
  size : 1 ≤ N
  precise : ∀ i, Precision (P i)
  tolerance : ∀ i, (P i).θ = theta N a i
  ceiling : ∀ i, 4*U*(n*M)/(P i).θ ≤ (Calibration.clock (P i).clocks)^2
  risk : ∀ i, (P i).batchRisk ≤ ε/10

theorem plan (h : Room n N a U γ η) (M : ℝ) (he : 0 < ε) :
    ∃ P, Plan P n N a U M ε := by
  choose P hp _ _ ht _ hc hr using fun i => fixed_precision
    (h.precision i).1 (h.precision i).2 (by norm_num : (0:ℝ) < 1)
    (by positivity : 0 < ε/10) 0 0 0 0 (4*U*(n*M))
  refine ⟨P,he,h.reach,h.size,hp,ht,hc,?_⟩
  intro i
  have hi := hr i
  norm_num at hi
  linarith

theorem Plan.cap (h : Plan P n N a U M ε) {W : ℝ} {L d : ℕ}
    (hw : 0 ≤ W) (hm : W ≤ M) (hd : d ≤ n) (hu : (L:ℝ) ≤ U*d) (i : Fin 10) :
    4*L*W ≤ (P i).θ*(Calibration.clock (P i).clocks)^2 := by
  have hu' := zero_lt_one.trans_le h.radius
  calc
    _ ≤ 4*(U*d)*W := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hu (by norm_num)) hw
    _ = 4*U*(d*W) := by ring
    _ ≤ 4*U*(n*M) := mul_le_mul_of_nonneg_left
      (mul_le_mul (Nat.cast_le.mpr hd) hm hw (Nat.cast_nonneg _)) (by positivity)
    _ ≤ _ := by
      rw [mul_comm (P i).θ]
      exact (div_le_iff₀ (h.precise i).pos).mp (h.ceiling i)

end PathPrinting.Electrical.Ten
