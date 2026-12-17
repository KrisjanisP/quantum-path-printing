module

public import PathPrinting.BatchChoice

@[expose] public section

namespace PathPrinting.Electrical.Board

/-- Scan the indices strictly below the default. -/
def scan (K : ℕ) (test : ℕ → Bool) : ℕ :=
  ((List.range K).find? test).getD K

theorem scan_eq (K : ℕ) (test : ℕ → Bool) :
    scan K test = firstIndex K test := by
  by_cases h : firstIndex K test < K
  · have hh : test (firstIndex K test) = true :=
      (firstIndex_hit_or_default K test).resolve_right (Nat.ne_of_lt h)
    have hf : (List.range K).find? test = some (firstIndex K test) := by
      apply List.find?_range_eq_some.mpr
      refine ⟨hh, List.mem_range.mpr h, ?_⟩
      intro j hj
      simp [firstIndex_previous K test hj]
    simp [scan, hf]
  · have heq : firstIndex K test = K := Nat.le_antisymm (firstIndex_le K test) (Nat.le_of_not_gt h)
    have hf : (List.range K).find? test = none := by
      apply List.find?_range_eq_none.mpr
      intro j hj
      have hp := firstIndex_previous K test (heq ▸ hj)
      simp [hp]
    simp [scan, hf, heq]

def powerKey (K m : ℕ) (hits : ℕ → ℕ) : ℕ :=
  scan K (fun j => decide (5*m < 12*hits j))

theorem powerKey_eq (K : ℕ) {m : ℕ} (hm : 0 < m) (hits : ℕ → ℕ) :
    powerKey K m hits =
      firstIndex K (fun j => decide ((5:ℝ)/12 < (hits j:ℝ)/m)) := by
  rw [powerKey, scan_eq]
  congr 1
  funext j
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 12) hm']
  rw [mul_comm (hits j : ℝ) 12]
  exact_mod_cast (show 5*m < 12*hits j ↔ 5*m < 12*hits j from Iff.rfl)

theorem powerKey_le (K m : ℕ) (hits : ℕ → ℕ) :
    powerKey K m hits ≤ K := by
  rw [powerKey, scan_eq]
  exact firstIndex_le _ _

end PathPrinting.Electrical.Board
