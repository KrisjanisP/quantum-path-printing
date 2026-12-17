module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace PathPrinting.Decisions

/-- The plus reading controls the error of the minus reading. -/
theorem plus_test (θ Pplus Pminus p eplus eminus : ℝ)
    (hθ : 0 < θ) (_hp : 0 ≤ Pplus) (hs : 0 ≤ Pminus-p ∧ Pminus-p ≤ Pplus)
    (heplus : |eplus-Pplus| ≤ θ/4) (heminus : |eminus-Pminus| ≤ θ) :
    (eplus ≤ θ/2 → Pplus ≤ θ ∧ |eminus-p| ≤ 2*θ) ∧
      (Pplus ≤ θ/4 → eplus ≤ θ/2) := by
  have ha := abs_le.mp heplus
  have hb := abs_le.mp heminus
  constructor
  · intro ht
    constructor
    · linarith
    · apply abs_le.mpr
      constructor <;> linarith
  · intro ht
    linarith

/-- A fixed-threshold estimate distinguishes two overlapping resistance ranges. -/
theorem threshold_decision (h R e : ℝ) (hh : 0 < h) (hR : 0 ≤ R)
    (he : |e-h/(h+R)| < 1/24) :
    (5/12 < e → R ≤ 2*h) ∧ (e ≤ 5/12 → h < R) := by
  have hd : 0 < h+R := by linarith
  have ha := abs_lt.mp he
  constructor
  · intro ht
    by_contra hn
    have hfrac : h/(h+R) < 1/3 := by
      apply (div_lt_iff₀ hd).2
      linarith
    linarith
  · intro ht
    by_contra hn
    have hfrac : 1/2 ≤ h/(h+R) := by
      apply (le_div_iff₀ hd).2
      linarith
    linarith

/-- First crossing of one half on the doubling schedule, including index zero. -/
theorem first_crossing (R : ℝ) (e : ℕ → ℝ) (hR : 0 ≤ R)
    (he : ∀ i, |e i - (2:ℝ)^i / ((2:ℝ)^i+R)| < 1/24) :
    ∃ i, 1/2 ≤ e i ∧ (∀ j < i, e j < 1/2) ∧
      max 1 (R/2) ≤ (2:ℝ)^i ∧ (2:ℝ)^i ≤ 4 * max 1 R := by
  classical
  have hex : ∃ i, 1/2 ≤ e i := by
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (2*R) (show (1:ℝ) < 2 by norm_num)
    refine ⟨i, ?_⟩
    have hp : 0 < (2:ℝ)^i := by positivity
    have hd : 0 < (2:ℝ)^i + R := by positivity
    have hf : 2/3 < (2:ℝ)^i / ((2:ℝ)^i + R) := by
      apply (lt_div_iff₀ hd).2
      linarith
    have ha := (abs_lt.mp (he i)).1
    linarith
  let i := Nat.find hex
  have hi : 1/2 ≤ e i := Nat.find_spec hex
  have hprev : ∀ j < i, e j < 1/2 := by
    intro j hj
    exact lt_of_not_ge (Nat.find_min hex hj)
  have hp : 0 < (2:ℝ)^i := by positivity
  have hd : 0 < (2:ℝ)^i + R := by positivity
  have hac := (abs_lt.mp (he i)).2
  have hlowR : R/2 ≤ (2:ℝ)^i := by
    by_contra hn
    have hf : (2:ℝ)^i / ((2:ℝ)^i + R) < 1/3 := by
      apply (div_lt_iff₀ hd).2
      linarith
    linarith
  have hl : max 1 (R/2) ≤ (2:ℝ)^i :=
    max_le (one_le_pow₀ (by norm_num)) hlowR
  have hu : (2:ℝ)^i ≤ 4 * max 1 R := by
    cases hi0 : i with
    | zero =>
      simp only [pow_zero]
      have := le_max_left (1:ℝ) R
      linarith
    | succ j =>
      have hpj : 0 < (2:ℝ)^j := by positivity
      have hdj : 0 < (2:ℝ)^j + R := by positivity
      have hj := hprev j (by simp [hi0])
      have haj := (abs_lt.mp (he j)).1
      have hbound : (2:ℝ)^j < 2*R := by
        by_contra hn
        have hf : 2/3 ≤ (2:ℝ)^j / ((2:ℝ)^j+R) := by
          apply (le_div_iff₀ hdj).2
          linarith
        linarith
      rw [pow_succ]
      have := le_max_right (1:ℝ) R
      nlinarith
  exact ⟨i, hi, hprev, hl, hu⟩

/-- Clipping a noisy probability to [1/2,1] preserves the error and makes
reciprocal inversion uniformly Lipschitz on the interval. -/
theorem clamped_reciprocal (h R e : ℝ) (hh : 0 < h) (hR : 0 ≤ R) (hRh : R ≤ h) :
    |1 / min 1 (max (1/2) e) - 1 - R/h| ≤ 4*|e-h/(h+R)| := by
  let a : ℝ := h/(h+R)
  let b : ℝ := min 1 (max (1/2) e)
  have hd : 0 < h+R := by linarith
  have ha : 1/2 ≤ a ∧ a ≤ 1 := by
    constructor
    · apply (le_div_iff₀ hd).2
      linarith
    · apply (div_le_iff₀ hd).2
      linarith
  have hb : 1/2 ≤ b ∧ b ≤ 1 := ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  have herr : |b-a| ≤ |e-a| := by
    apply abs_le.mpr
    constructor
    all_goals
      dsimp [b]
      rw [min_def, max_def]
      split_ifs <;> linarith [le_abs_self (e-a), neg_le_abs (e-a)]
  have hapos : 0 < a := by linarith [ha.1]
  have hbpos : 0 < b := by linarith [hb.1]
  have hprod : 1/4 ≤ a*b := by nlinarith [mul_nonneg (sub_nonneg.mpr ha.1) (sub_nonneg.mpr hb.1)]
  have heq : 1/b - 1 - R/h = (a-b)/(a*b) := by
    dsimp [a]
    field_simp
    ring
  change |1/b - 1 - R/h| ≤ _
  rw [heq, abs_div, abs_of_pos (mul_pos hapos hbpos), abs_sub_comm]
  apply (div_le_iff₀ (mul_pos hapos hbpos)).2
  have hn := abs_nonneg (e-a)
  have hm := mul_nonneg hn (sub_nonneg.mpr hprod)
  change |b-a| ≤ 4 * |e-a| * (a*b)
  nlinarith
