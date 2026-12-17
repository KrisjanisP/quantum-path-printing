module

public import PathPrinting.BandRatio

@[expose] public section
namespace PathPrinting.Electrical.Board

abbrev Sample (m : ℕ) := Option (Fin (m+1))

noncomputable def signal {m : ℕ} : Sample m → ℝ
  | none => 1
  | some a => (a.val:ℝ)/m

def low {m : ℕ} : Sample m → Bool
  | none => false
  | some a => decide (12*a.val ≤ 5*m)

def frac {m : ℕ} : Sample m → ℕ × ℕ
  | none => (0,1)
  | some a => if 2*a.val ≤ m then (1,1) else (m-a.val,a.val)

theorem low_eq {m : ℕ} (a : Sample m) : low a = decide (signal a ≤ 5/12) := by
  cases a with
  | none => norm_num [low, signal]
  | some a =>
    apply Bool.eq_iff_iff.mpr
    simp only [low, decide_eq_true_eq]
    rw [signal]
    by_cases hm : m = 0
    · have ha : a.val = 0 := by have := a.isLt; omega
      norm_num [hm, ha]
    · have hpos : (0:ℝ) < m := by exact_mod_cast (Nat.pos_of_ne_zero hm)
      rw [div_le_div_iff₀ hpos (by norm_num : (0:ℝ) < 12), mul_comm (a.val:ℝ)]
      exact_mod_cast Iff.rfl

theorem high_eq {m : ℕ} (a : Sample m) : (!low a) = decide (5/12 < signal a) := by
  simp [low_eq, ← decide_not, not_le]

theorem frac_bounds {m : ℕ} (a : Sample m) :
    0 < (frac a).2 ∧ (frac a).1 ≤ (frac a).2 ∧ (frac a).2 ≤ m+1 := by
  cases a with
  | none => simp [frac]
  | some a =>
    have ha := a.isLt
    by_cases h : 2*a.val ≤ m
    · simp [frac, h]
    · simp only [frac, ite_eq_right h]
      exact ⟨by omega, by omega, by omega⟩

theorem frac_eq {m : ℕ} (H : ℝ) (a : Sample m) :
    decodeR H (signal a) = H*(((frac a).1:ℝ)/(frac a).2) := by
  cases a with
  | none =>
    norm_num [signal, frac, decodeR, max_eq_right (by norm_num : (1:ℝ)/2 ≤ 1)]
  | some a =>
    have ha : a.val ≤ m := Nat.le_of_lt_succ a.isLt
    by_cases hm : m = 0
    · have hz : a.val = 0 := by omega
      norm_num [signal, frac, decodeR, hm, hz,
        max_eq_left (by norm_num : (0:ℝ) ≤ 1/2), min_eq_right (by norm_num : (1:ℝ)/2 ≤ 1)]
    · have hpos : (0:ℝ) < m := by exact_mod_cast (Nat.pos_of_ne_zero hm)
      by_cases h : 2*a.val ≤ m
      · have hb : (a.val:ℝ)/m ≤ 1/2 := by
          rw [div_le_div_iff₀ hpos (by norm_num : (0:ℝ) < 2), one_mul, mul_comm (a.val:ℝ)]
          exact_mod_cast h
        norm_num [signal, frac, decodeR, h, max_eq_left hb,
          min_eq_right (by norm_num : (1:ℝ)/2 ≤ 1)]
      · have hb : (1:ℝ)/2 ≤ (a.val:ℝ)/m := by
          rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 2) hpos, one_mul, mul_comm (a.val:ℝ)]
          exact_mod_cast (show m ≤ 2*a.val by omega)
        have hc : (a.val:ℝ)/m ≤ 1 := (div_le_one hpos).mpr (by exact_mod_cast ha)
        have hd : (a.val:ℝ) ≠ 0 := by exact_mod_cast (show a.val ≠ 0 by omega)
        simp only [signal, frac, ite_eq_right h, decodeR,
          max_eq_right hb, min_eq_right hc, one_div_div, div_sub_one hd, Nat.cast_sub ha]

end PathPrinting.Electrical.Board
