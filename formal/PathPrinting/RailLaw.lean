module

public import PathPrinting.RailRates
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section
namespace PathPrinting.Hidden
open Adversary
variable {n K D T : ℕ}

theorem length_range (hn : 2 ≤ n) (hl : 16*Real.logb 2 n ≤ K) :
    16 ≤ K ∧ 16 * Nat.log 2 n ≤ K := by
  have hl' : 16 * Nat.log 2 n ≤ K := by
    have he := Real.natLog_le_logb n 2
    norm_num only [Nat.cast_ofNat] at he
    exact_mod_cast (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 16)).trans hl
  have h₁ : 1 ≤ Nat.log 2 n :=
    (show 1 ≤ Nat.log 2 2 by decide).trans (Nat.log_mono_right hn)
  exact ⟨by omega,hl'⟩

/-- Both list rows of the lower-bound table, with the real logarithm in
the paper's distance range. The budgets count single-address queries. -/
theorem list_rates {H J : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup J] [InnerProductSpace ℂ J]
    (hn : 2 ≤ n) (hl : 16*Real.logb 2 n ≤ K) (hk : K < n) (hd : 3 ≤ D) :
    (∀ c : Circuit (Request n 2) (Neighbor n) H J (List (Fin n)),
      PrintsLists hk (c.Wins T) → Real.sqrt ((n:ℝ)*K) ≤ 4608*T) ∧
    (∀ d : PMF (Tree (Request n 2) (Neighbor n) (List (Fin n)) T),
      PrintsLists hk (Wins d) → n ≤ 3072*T) ∧
    (∀ c : Circuit (Request n (width D)) (Reply n (width D)) H J (List (Fin n)),
      PrintsSlots hk D (c.Wins T) → Real.sqrt ((n:ℝ)*D*K) ≤ 9216*T) ∧
    (∀ d : PMF (Tree (Request n (width D)) (Reply n (width D)) (List (Fin n)) T),
      PrintsSlots hk D (Wins d) → n*D ≤ 6144*T) := by
  obtain ⟨hK,hlog⟩ := length_range hn hl
  exact ⟨list_quantum hK hlog,list_classical hK hlog,
    slots_quantum hK hlog hd,slots_classical hK hlog hd⟩

end PathPrinting.Hidden
