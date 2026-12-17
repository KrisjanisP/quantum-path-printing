module

public import PathPrinting.FirstCut
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

noncomputable section

namespace PathPrinting.Forest.Search

open Schedule
open scoped BigOperators

variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)

def rounds (V : Type) [Fintype V] : ℕ := 7*(Nat.log 2 (Fintype.card V)+1)

def followTests (k : ℕ) : ℕ := 2*rounds V + rounds V*(Q.b+2+k*5)

def powers (n k : ℕ) (i : Q.Clock) : ℕ :=
  n*(∑ j ∈ Finset.range (i.val+1), Schedule.steps (Schedule.tick j) 11) +
    (n*Q.followTests k + rounds V*k) *
      max (Schedule.steps (4*Schedule.tick i) 11) (Schedule.steps (longClock i) 17)

theorem powers_le (n k : ℕ) (i : Q.Clock) :
    Q.powers n k i ≤
      (156*n + (n*Q.followTests k+rounds V*k)*38912)*Schedule.tick i := by
  have hw := Schedule.work_le 11 1 n i.val (by omega)
  have hs : n * (∑ j ∈ Finset.range (i.val+1), Schedule.steps (Schedule.tick j) 11) ≤
      156*n*Schedule.tick i := by
    unfold Schedule.work at hw
    nlinarith
  have ht := Schedule.tick_ge i.val
  have h1 := (Schedule.steps_lt (4*Schedule.tick i.val) 11 (by omega)).le
  have h2 := (Schedule.steps_lt (longClock i.val) 17 (by unfold longClock; omega)).le
  have hm : max (Schedule.steps (4*Schedule.tick i.val) 11)
      (Schedule.steps (longClock i.val) 17) ≤ 38912 * Schedule.tick i.val := by
    apply max_le <;> unfold longClock at * <;> omega
  have hm' := Nat.mul_le_mul_left (n*Q.followTests k + rounds V*k) hm
  unfold powers
  nlinarith

theorem powers_of_volume (n k : ℕ) (i : Q.Clock)
    (hvol : (tick i:ℝ)^2 / Q.H ≤ 1024 * Q.volume) :
    (Q.powers n k i:ℝ) ≤
      ((156*n + (n*Q.followTests k+rounds V*k)*38912 : ℕ):ℝ)*32*Real.sqrt (Q.H*Q.volume) := by
  have hH : (0:ℝ) < Q.H := by
    exact_mod_cast (show 0 < Q.H from lt_of_lt_of_le (by decide) Q.H_pos)
  have hsq : (Schedule.tick i : ℝ)^2 ≤ 1024 * (Q.H * Q.volume) := by
    have h := (div_le_iff₀ hH).mp hvol
    nlinarith
  have hv : 0 ≤ Q.H * Q.volume := by nlinarith [sq_nonneg (Schedule.tick i : ℝ)]
  have ht : (Schedule.tick i : ℝ) ≤ 32 * Real.sqrt (Q.H*Q.volume) := by
    have hroot := Real.sq_sqrt hv
    have hnon := Real.sqrt_nonneg (Q.H*Q.volume)
    nlinarith
  have hn : (Q.powers n k i : ℝ) ≤
      ((156*n + (n*Q.followTests k+rounds V*k)*38912 : ℕ):ℝ) * (Schedule.tick i : ℝ) := by
    exact_mod_cast Q.powers_le n k i
  exact hn.trans (by nlinarith [mul_nonneg (show (0:ℝ) ≤
    ((156*n + (n*Q.followTests k+rounds V*k)*38912 : ℕ):ℝ) by positivity) (sub_nonneg.mpr ht)])

theorem success_powers (n k : ℕ) (est : Q.Estimates) (ω : Q.Draws)
    (hs : Q.Success k est ω) (i : Q.Clock) (hi : Q.stop est = some i) :
    (Q.powers n k i:ℝ) ≤
      ((156*n + (n*Q.followTests k+rounds V*k)*38912 : ℕ):ℝ)*32*Real.sqrt (Q.H*Q.volume) := by
  obtain ⟨j,hj,_,hvol,_⟩ := hs
  obtain rfl := Option.some.inj (hj.symm.trans hi)
  exact Q.powers_of_volume _ _ _ hvol

end PathPrinting.Forest.Search
