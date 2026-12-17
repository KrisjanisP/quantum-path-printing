module

public import PathPrinting.Scatter
public import PathPrinting.Generator
public import PathPrinting.Variance

@[expose] public section
noncomputable section
namespace PathPrinting.SeedWalk

open BadWalk
open scoped RealInnerProductSpace
variable {u : ℕ}

def motion (v : Torus u → ℝ) (i : Fin 4) : ℝ := ∑ x, (shift v i x)^2

/-- Inverse translations and inverse shears on the torus. The constants
are independent of the side length, including side length one. -/
theorem poincare (v : Torus u → ℝ) (hv : ∑ x, v x = 0) :
    ∑ x, (v x)^2 ≤ 400 * (motion v 0 + motion v 1) + 270 * (motion v 2 + motion v 3) := by
  let F := spectrum v
  let c : ℝ := Fintype.card (Torus u)
  have hp (i : Fin 4) : (∑ p, ‖spectrum (shift v i) p‖^2) = c * motion v i :=
    parseval _
  have a : ∑ p, drift F p = c * motion v 0 := by
    rw [← hp]
    simp only [shift_zero,norm_mul,mul_pow,drift,chord,F]
  have b : ∑ p, drift (flip F) p = c * motion v 1 := by
    rw [← hp, ← flip_sum (drift (flip F))]
    simp only [shift_one,norm_mul,mul_pow,drift,chord,F,flip,Prod.swap_swap,Prod.fst_swap]
  have d : movement F 1 = c * motion v 2 := by
    rw [← hp]
    simp only [shift_two,movement,F]
  have e : movement (flip F) 1 = c * motion v 3 := by
    rw [← hp,← flip_sum (fun p => ‖spectrum (shift v 3) p‖^2)]
    simp only [shift_three,movement,F,flip,Prod.swap_swap]
  have h := transport F (spectrum_zero v hv)
  rw [a,b,d,e,show massOn F Finset.univ = c * ∑ x, (v x)^2 from parseval _] at h
  have hc : 0 < c := by unfold c; positivity
  apply (mul_le_mul_iff_right₀ hc).mp
  linarith

def rate : ℝ := 1 - 1/200000

theorem rate_range : 0 ≤ rate ∧ rate < 1 := by norm_num [rate]

theorem command_gap (v : EuclideanSpace ℝ (Torus u)) (hv : ⟪uniform,v⟫ = 0) :
    ‖transition (command u) v‖ ≤ rate * ‖v‖ := by
  have hsum : ∑ x, v x = 0 := by
    simp only [PiLp.inner_apply,RCLike.inner_apply,starRingEnd_apply,star_trivial,
      uniform,← Finset.sum_mul] at hv
    exact (mul_eq_zero.mp hv).resolve_right (by positivity)
  have h : ‖v‖^2 ≤ 400 * (motion v 0 + motion v 1) + 270 * (motion v 2 + motion v 3) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact poincare _ hsum
  have bound (i : Fin 4) :
      motion v i ≤ 64 * (‖v‖^2 - ‖transition (command u) v‖^2) :=
    loss_bound (command u) v (true,i,false) (false,i,false)
  have hle : ‖v‖^2 ≤ 85760 * (‖v‖^2 - ‖transition (command u) v‖^2) := by
    linarith [bound 0,bound 1,bound 2,bound 3]
  apply le_of_sq_le_sq _ (mul_nonneg rate_range.1 (norm_nonneg _))
  rw [mul_pow,rate]
  linarith [sq_nonneg ‖v‖]

/-- The exact sixteen-label distribution, with multiplicity, contracts
the whole mean-zero space. No spectral-gap hypothesis is needed. -/
theorem mixes (u : ℕ) : Expander.Mixes (transition (command u)) uniform rate :=
  transition_mixes _ _ command_gap

end PathPrinting.SeedWalk
