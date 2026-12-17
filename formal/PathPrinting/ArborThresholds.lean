module

public import PathPrinting.ScanRatio
public import PathPrinting.ProbeSearch

@[expose] public section
namespace PathPrinting.Forest.Arbor

open Search

/-- The calibration test in `Terminal.calBit`, on trial and hit counts. -/
def calBitCounts (n h : ℕ) : Bool := decide (n = 0 ∨ 128*h ≤ n)

/-- The connectivity test in `Search.sense`, on trial and hit counts. -/
def senseCounts (n h : ℕ) : Bool := decide (0 < n ∧ n < 8*h)

def halfBitCounts (n h : ℕ) : Bool := decide (0 < n ∧ n ≤ 2*h)

/-- The strict quarter test in `Terminal.rootScan`, on trial and hit counts. -/
def rootBitCounts (n h : ℕ) : Bool := decide (0 < n ∧ n < 4*h)

theorem calBitCounts_eq (n h : ℕ) :
    calBitCounts n h = decide ((h:ℝ)/n ≤ 1/128) := by
  by_cases hn : n = 0
  · norm_num [calBitCounts, hn]
  · have hp : 0 < n := Nat.pos_of_ne_zero hn
    simp only [calBitCounts, hn, false_or, le_one128_iff n h hp]

theorem senseCounts_eq (n h : ℕ) :
    senseCounts n h = decide ((1/8:ℝ) < (h:ℝ)/n) := by
  by_cases hn : n = 0
  · norm_num [senseCounts, hn]
  · have hp : 0 < n := Nat.pos_of_ne_zero hn
    simp only [senseCounts, hp, true_and, eighth_lt_iff n h hp]

theorem halfBitCounts_eq (n h : ℕ) :
    halfBitCounts n h = Terminal.halfBit ((h:ℝ)/n) := by
  by_cases hn : n = 0
  · norm_num [halfBitCounts, Terminal.halfBit, hn]
  · have hp : 0 < n := Nat.pos_of_ne_zero hn
    simp only [halfBitCounts, Terminal.halfBit, hp, true_and, half_le_iff n h hp]

theorem rootBitCounts_eq (n h : ℕ) :
    rootBitCounts n h = decide ((1/4:ℝ) < (h:ℝ)/n) := by
  by_cases hn : n = 0
  · norm_num [rootBitCounts, hn]
  · have hp : 0 < n := Nat.pos_of_ne_zero hn
    have hnR : (0:ℝ) < n := by exact_mod_cast hp
    have hc : (1/4:ℝ) < (h:ℝ)/n ↔ n < 4*h := by
      rw [lt_div_iff₀ hnR]
      constructor
      · intro H
        have : (n:ℝ) < 4*h := by linarith
        exact_mod_cast this
      · intro H
        have : (n:ℝ) < 4*h := by exact_mod_cast H
        linarith
    simp only [rootBitCounts, hp, true_and, hc]

/-- The one-sided length comparison for two tallies with a common trial count.
With zero trials the two estimated lengths are equal and strictly positive. -/
def lengthCompareCounts (n h b : ℕ) : Bool :=
  decide (0 < n ∧
    5 * gapCount n h * divisor n b ≤ 4 * gapCount n b * divisor n h)

theorem lengthCompareCounts_eq {V : Type} {G : SimpleGraph V} (Q : Search G)
    (n h b : ℕ) (hh : h ≤ n) (hb : b ≤ n) (j : Q.Scale) :
    lengthCompareCounts n h b =
      decide (5 * Q.lengthValue j ((h:ℝ)/n) ≤ 4 * Q.lengthValue j ((b:ℝ)/n)) := by
  by_cases hn : n = 0
  · have hp : (0:ℝ) < (2:ℝ)^j.val := by positivity
    have hc : ¬ (5:ℝ) * (4 * 2^j.val) ≤ 4 * (4 * 2^j.val) := by linarith
    norm_num [lengthCompareCounts, hn, lengthValue, hc]
  · have hp : 0 < n := Nat.pos_of_ne_zero hn
    simp [lengthCompareCounts, hp, Q.lengthValue_compare n h b hp hh hb j]

end PathPrinting.Forest.Arbor
