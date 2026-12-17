module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace PathPrinting.Electrical

/-- First successful exponent, defaulting to the largest exponent. -/
noncomputable def firstIndex (K : ℕ) (small : ℕ → Bool) : ℕ :=
  if h : ∃ j, j ≤ K ∧ small j = true then Nat.find h else K

noncomputable def firstSmall (K : ℕ) (small : ℕ → Bool) : ℝ :=
  (2 : ℝ) ^ firstIndex K small

def cappedBypass (H : ℝ) (r : Option ℝ) : ℝ :=
  match r with
  | none => H
  | some v => min H (1 + v)

/-- Comparisons are only required at tested exponents. -/
def ComparisonRule (K : ℕ) (small : ℕ → Bool) (r : Option ℝ) : Prop :=
  ∀ j, j ≤ firstIndex K small → match r with
    | none => small j = false
    | some v => (small j = true → v ≤ 2 * (2 : ℝ)^j) ∧
        (small j = false → (2 : ℝ)^j < v)

theorem firstIndex_le (K : ℕ) (small : ℕ → Bool) : firstIndex K small ≤ K := by
  classical
  unfold firstIndex
  split
  · rename_i h
    exact (Nat.find_spec h).1
  · exact le_rfl

theorem firstIndex_previous (K : ℕ) (small : ℕ → Bool) {j : ℕ}
    (hj : j < firstIndex K small) : small j = false := by
  classical
  have hjK : j ≤ K := le_trans (Nat.le_of_lt hj) (firstIndex_le K small)
  unfold firstIndex at hj
  split at hj
  · rename_i h
    have hn := Nat.find_min h hj
    cases hs : small j <;> simp_all
  · rename_i h
    cases hs : small j <;> simp_all

theorem firstIndex_hit_or_default (K : ℕ) (small : ℕ → Bool) :
    small (firstIndex K small) = true ∨ firstIndex K small = K := by
  classical
  unfold firstIndex
  split
  · rename_i h
    exact Or.inl (Nat.find_spec h).2
  · exact Or.inr rfl

theorem firstSmall_bounds (K : ℕ) (small : ℕ → Bool) :
    1 ≤ firstSmall K small ∧ firstSmall K small ≤ (2 : ℝ)^K := by
  unfold firstSmall
  constructor
  · simpa using (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num)
      (Nat.zero_le (firstIndex K small)))
  · exact pow_le_pow_right₀ (by norm_num) (firstIndex_le K small)

theorem firstSmall_spec (K : ℕ) (small : ℕ → Bool) (r : Option ℝ)
    (hr : ∀ v, r = some v → 0 ≤ v) (rule : ComparisonRule K small r) :
    cappedBypass ((2 : ℝ)^K) r / 3 ≤ firstSmall K small ∧
      firstSmall K small ≤ 2 * cappedBypass ((2 : ℝ)^K) r := by
  have hb := firstSmall_bounds K small
  have hh := firstIndex_hit_or_default K small
  cases r with
  | none =>
      have hdefault : firstIndex K small = K := by
        rcases hh with hh | hh
        · have hf : small (firstIndex K small) = false := rule _ le_rfl
          simp [hh] at hf
        · exact hh
      simp only [cappedBypass, firstSmall, hdefault]
      have hp : (0 : ℝ) ≤ 2^K := le_trans (by norm_num) hb.1 |>.trans hb.2
      constructor <;> linarith
  | some v =>
      have hv : 0 ≤ v := hr v rfl
      have hcap : cappedBypass ((2 : ℝ)^K) (some v) = min ((2 : ℝ)^K) (1 + v) := rfl
      rw [hcap]
      constructor
      · rcases hh with hh | hh
        · have hsmall := (rule (firstIndex K small) le_rfl).1 hh
          have hmin : min ((2 : ℝ)^K) (1 + v) ≤ 1 + v := min_le_right _ _
          change _ ≤ (2 : ℝ)^firstIndex K small
          have hone := hb.1
          change 1 ≤ (2 : ℝ)^firstIndex K small at hone
          linarith
        · have hmin : min ((2 : ℝ)^K) (1 + v) ≤ (2 : ℝ)^K := min_le_left _ _
          change _ ≤ (2 : ℝ)^firstIndex K small
          rw [hh]
          have hp : (0 : ℝ) ≤ 2^K := le_trans (by norm_num) hb.1 |>.trans hb.2
          linarith
      · have hu : firstSmall K small ≤ 2 * (1 + v) := by
          cases hj : firstIndex K small with
          | zero =>
              simp only [firstSmall, hj, pow_zero]
              linarith
          | succ n =>
              have hprev : small n = false := firstIndex_previous K small (by omega)
              have hn : n ≤ firstIndex K small := by omega
              have hvlarge := (rule n hn).2 hprev
              change (2 : ℝ)^firstIndex K small ≤ _
              rw [hj, pow_succ]
              linarith
        have hcapK : firstSmall K small ≤ 2 * (2 : ℝ)^K := by
          have hp : (0 : ℝ) ≤ 2^K := le_trans (by norm_num) hb.1 |>.trans hb.2
          linarith
        rcases le_total ((2 : ℝ)^K) (1 + v) with h | h
        · rw [min_eq_left h]; exact hcapK
        · rw [min_eq_right h]; exact hu

end PathPrinting.Electrical
