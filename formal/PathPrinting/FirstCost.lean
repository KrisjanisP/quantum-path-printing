module

public import PathPrinting.Schedule
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section

namespace PathPrinting.Schedule

theorem first_clock_le {K : ℕ} (est : Index K → ℝ) (t : ℝ)
    (i : Fin (K+1)) (h : first est t = some i) (M : ℝ) (hm : 1 ≤ M)
    (haccept : ∀ j : Fin (K+1), M ≤ (Calibration.clock j)^2 →
      est (j,false) ≤ t) :
    Calibration.clock i ≤ 2 * Real.sqrt M := by
  have hs : (Real.sqrt M)^2 = M := Real.sq_sqrt (by linarith)
  have hs0 := Real.sqrt_nonneg M
  by_cases hi : i.val = 0
  · have hc : Calibration.clock i = 2 := by simp [hi, Calibration.clock]
    rw [hc]
    nlinarith
  · let j : Fin (K+1) := ⟨i.val - 1, by have := i.isLt; omega⟩
    have hj : j < i := by simp only [Fin.lt_def, j]; omega
    have hbelow : (Calibration.clock j)^2 < M := by
      by_contra hn
      obtain ⟨k, hk, hkfirst, _⟩ := first_some est t j (haccept j (le_of_not_gt hn))
      have hki : k = i := Option.some.inj (hkfirst.symm.trans h)
      subst k
      exact (not_le_of_gt hj) hk
    have hc : Calibration.clock i / 2 = Calibration.clock j := by
      have heq : i.val = j.val + 1 := by dsimp [j]; omega
      conv_lhs => rw [heq]
      exact Calibration.clock_succ_half j.val
    have hj0 := Calibration.clock_ge_two j
    nlinarith

theorem first_cost {K : ℕ} (est : Index K → ℝ) (t : ℝ)
    (i : Fin (K+1)) (h : first est t = some i) (M : ℝ) (hm : 1 ≤ M)
    (haccept : ∀ j : Fin (K+1), M ≤ (Calibration.clock j)^2 →
      est (j,false) ≤ t) (a n : ℕ) :
    (work a 1 n i : ℝ) ≤ (n:ℝ) * ((12:ℝ) * ((a:ℝ)+2) * Real.sqrt M) := by
  have hw := work_le a 1 n i (by norm_num)
  have hwcast : (work a 1 n i : ℝ) ≤
      (n:ℝ) * (2 * (2+1) * ((a:ℝ)+2) * (tick i : ℝ)) := by
    exact_mod_cast hw
  have hw' : (work a 1 n i : ℝ) ≤
      (n:ℝ) * (6 * ((a:ℝ)+2) * Calibration.clock i) := by
    norm_num [tick_cast] at hwcast ⊢
    exact hwcast
  have hc := first_clock_le est t i h M hm haccept
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have ha : (0:ℝ) ≤ (a:ℝ) + 2 := by positivity
  nlinarith [mul_nonneg hn (mul_nonneg ha (sub_nonneg.mpr hc))]

end PathPrinting.Schedule
