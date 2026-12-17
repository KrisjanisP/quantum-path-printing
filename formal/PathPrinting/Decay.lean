module

public import PathPrinting.Confidence
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section
noncomputable section
namespace PathPrinting.Confidence

/-- Number of repetitions for failure at most δ from one-trial success p. -/
def repeats (p δ : ℝ) := ⌈-Real.log δ / p⌉₊

theorem decay {p δ : ℝ} (hp : 0 < p) (hu : p ≤ 1) (hδ : 0 < δ)
    {n : ℕ} (hn : repeats p δ ≤ n) : (1-p)^n ≤ δ := by
  have hl := (div_le_iff₀ hp).mp
    ((Nat.le_ceil (-Real.log δ / p)).trans (Nat.cast_le.mpr hn))
  calc
    (1-p)^n ≤ Real.exp (-p)^n := pow_le_pow_left₀ (by linarith)
      (by linarith [Real.add_one_le_exp (-p)]) _
    _ = Real.exp (n*(-p)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (Real.log δ) := Real.exp_le_exp.mpr (by linarith)
    _ = δ := Real.exp_log hδ

end PathPrinting.Confidence
