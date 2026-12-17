module

public import PathPrinting.BudgetWeights

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Ten

theorem shift {N C U η X Y : ℝ} (hN : 1 ≤ N) (hη : 0 < η) (hX : 0 ≤ X)
    (i : Fin 10) (hs : 25600*U*C ≤ η*N^3)
    (h : η*N^32*Y^2 ≤ 256*U*(C*N*N^(90-10*i.val))*X^2) :
    10*N^14 * (factor N i * Y) ≤ factor N (up i)*X := by
  have hn : 0 < N := by linarith
  have hp : 0 < η*N^32 := by positivity
  have hf : 0 ≤ factor N (up i)*X := by
    exact mul_nonneg (pow_nonneg (le_of_lt hn) _) hX
  have hsquare : (10*N^14 * (factor N i * Y))^2 ≤ (factor N (up i)*X)^2 := by
    apply (mul_le_mul_iff_left₀ hp).mp
    calc
      (10*N^14 * (factor N i * Y))^2 * (η*N^32) =
          (100*N^28*(factor N i)^2)*(η*N^32*Y^2) := by ring
      _ ≤ (100*N^28*(factor N i)^2) *
          (256*U*(C*N*N^(90-10*i.val))*X^2) := by
            exact mul_le_mul_of_nonneg_left h (by positivity)
      _ = (25600*U*C) * (N^29*(factor N i)^2*N^(90-10*i.val)*X^2) := by ring
      _ ≤ (η*N^3) * (N^29*(factor N i)^2*N^(90-10*i.val)*X^2) := by
            exact mul_le_mul_of_nonneg_right hs (by positivity)
      _ = (η*N^32*X^2) * ((factor N i)^2*N^(90-10*i.val)) := by ring
      _ ≤ (η*N^32*X^2) * (factor N (up i))^2 := by
            exact mul_le_mul_of_nonneg_left (weight_slack hN i) (by positivity)
      _ = (factor N (up i)*X)^2 * (η*N^32) := by ring
  exact le_of_sq_le_sq hsquare hf

theorem overlap_bound {N U a γ : ℝ} {n : ℕ} (hN : 1 ≤ N) (hU : 0 < U)
    (ha : 0 < a) (hg : 0 < γ) (hn : (Nat.log 2 n:ℝ)+1 ≤ N) (i : Fin 10) :
    Locality.overlap n U (theta N a i/16) γ ≤
      (2602*U/((a/16)*γ^2))*N*N^(90-10*i.val) := by
  have hnp : 0 < N := by linarith
  unfold Locality.overlap theta
  calc
    _ ≤ N * (2602*U/(a/N^(90-10*i.val)/16*γ^2)) := by
      exact mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by
      field_simp

end PathPrinting.Electrical.Ten

