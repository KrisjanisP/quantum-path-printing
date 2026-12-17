module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace PathPrinting.Grover
open scoped BigOperators

/-- Amplitudes relative to the initial uniform amplitude, on marked
and unmarked slots respectively. The algorithm never reads `p`. -/
def turn (p : ℝ) (x : ℝ × ℝ) :=
  ((1-2*p)*x.1 + 2*(1-p)*x.2, -2*p*x.1 + (1-2*p)*x.2)

def orbit (p : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1,1)
  | j+1 => turn p (orbit p j)

theorem energy (p : ℝ) (j : ℕ) :
    p*(orbit p j).1^2 + (1-p)*(orbit p j).2^2 = 1 := by
  induction j with
  | zero => simp [orbit]
  | succ j ih =>
    simp only [orbit, turn]
    nlinarith [ih]

private def potential (p : ℝ) (x : ℝ × ℝ) :=
  (x.1-x.2)*(p*x.1+(1-p)*x.2)

private theorem telescope (p : ℝ) (M : ℕ) :
    potential p (orbit p M) =
      2*(M : ℝ) - 4*∑ j ∈ Finset.range M, p*(orbit p j).1^2 := by
  induction M with
  | zero => simp [potential, orbit]
  | succ M ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have he := energy p M
    have hs : potential p (orbit p (M+1)) =
        potential p (orbit p M) + 2 - 4*p*(orbit p M).1^2 := by
      simp only [orbit, potential, turn]
      nlinarith [he]
    rw [hs, ih]
    ring

/-- The mean hit probability is at least one quarter. The potential
telescopes the deviation of the probabilities from one half. -/
theorem average {p : ℝ} {M : ℕ} (hp : 0 < p) (hu : p ≤ 1/2)
    (hm : 4 ≤ p*(M:ℝ)^2) :
    (M:ℝ)/4 ≤ ∑ j ∈ Finset.range M, p*(orbit p j).1^2 := by
  have hc : 0 < p*(1-p) := mul_pos hp (by linarith)
  have he := energy p M
  let a := (orbit p M).1
  let b := (orbit p M).2
  have hid : p*(1-p)*(a-b)^2 + (p*a+(1-p)*b)^2 = 1 := by
    dsimp [a, b]
    nlinarith [he]
  have hleft : 0 ≤ p*(1-p)*(a-b)^2 := mul_nonneg (le_of_lt hc) (sq_nonneg _)
  have hright : 0 ≤ (p*a+(1-p)*b)^2 := sq_nonneg _
  have hprod : p*(1-p)*(potential p (orbit p M))^2 ≤ 1 := by
    have hmul := mul_nonneg (sub_nonneg.mpr (show p*(1-p)*(a-b)^2 ≤ 1 by linarith))
      (sub_nonneg.mpr (show (p*a+(1-p)*b)^2 ≤ 1 by linarith))
    have hid' : p*(1-p)*(potential p (orbit p M))^2 =
        (p*(1-p)*(a-b)^2)*((p*a+(1-p)*b)^2) := by
      dsimp [potential, a, b]
      ring
    rw [hid']
    nlinarith
  have hM : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  have hbound : 2 ≤ p*(1-p)*(M:ℝ)^2 := by
    have h := mul_nonneg (by linarith : 0 ≤ 1/2-p) (mul_nonneg (le_of_lt hp) (sq_nonneg (M:ℝ)))
    nlinarith
  have hv : potential p (orbit p M) ≤ (M : ℝ) := by
    by_contra hn
    have hs : (M : ℝ)^2 ≤ (potential p (orbit p M))^2 := by nlinarith
    have h := mul_nonneg (le_of_lt hc) (sub_nonneg.mpr hs)
    nlinarith
  have ht := telescope p M
  linarith

end PathPrinting.Grover
