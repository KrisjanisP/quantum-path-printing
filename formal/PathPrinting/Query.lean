module

public import PathPrinting.FreshLaw
public import PathPrinting.SearchPlan

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open Schedule MeasureTheory
open scoped PathPrinting.GraphFlow
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)

def coefficient (n k : ℕ) := 156*n + (n*Q.followTests k + rounds V*k)*38912

/-- Every input to the strategy, including inaccurate measurements
and a failed calibration, is subject to the deadline. -/
theorem hard_cap (n k : ℕ) (e : Q.Observations k) :
    Q.charge n k e ≤ Q.coefficient n k * tick Q.K := by
  rw [charge]
  cases Q.stop (Q.slice e none) with
  | none =>
    have h : prefixCost n (Q.K+1) ≤ Q.powers n k (Fin.last Q.K) :=
      Nat.le_add_right _ _
    exact h.trans (Q.powers_le n k _)
  | some i =>
    apply (Q.powers_le n k i).trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt)))

def localBudget (n k : ℕ) : ℝ :=
  (Q.coefficient n k:ℝ) * 32 * Real.sqrt (Q.H*Q.volume)

theorem charge_on_success (n k : ℕ) (e : Q.Observations k) (ω : Q.Samples)
    (h : Q.Wins e ω) : (Q.charge n k e:ℝ) ≤ Q.localBudget n k := by
  obtain ⟨i,hi,_,hvol,_⟩ := h
  rw [charge,hi]
  exact Q.powers_of_volume n k i hvol

def OnTime (n k : ℕ) (e : Q.Observations k) (ω : Q.Samples) : Prop :=
  Q.Wins e ω ∧ (Q.charge n k e:ℝ) ≤ Q.localBudget n k

/-- A fixed-predicate component query. The strategy is valid on every
input, and cost and correctness hold jointly for the finite experiment.
Cost here counts controlled walk powers, with classical processing free. -/
theorem first_edge [MeasurableSpace (Option G.edgeSet)]
    [MeasurableSingletonClass (Option G.edgeSet)]
    (hQ : Q.Valid) (δ : ℝ) (hδ : 0 < δ) :
    let k := Q.freshDraws δ
    let n := Q.freshTrials δ
    (∀ x y, Q.Strategy n k (fun e ω => Q.run e ω x y) (fun e _ => Q.charge n k e)) ∧
    (∀ e, Q.charge n k e ≤ Q.coefficient n k * tick Q.K) ∧
    (Q.freshLaw k).real {u | ¬ Q.OnTime n k (Confidence.estimate n u.1) u.2} ≤ δ := by
  refine ⟨Q.run_strategy _ _,Q.hard_cap _ _,?_⟩
  apply (measureReal_mono ?_).trans (Q.fresh_confident hQ δ hδ)
  intro u hu hw
  exact hu ⟨hw,Q.charge_on_success _ _ _ _ hw⟩

end PathPrinting.Forest.Search
