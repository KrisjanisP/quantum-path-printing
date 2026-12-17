module

public import PathPrinting.BallBudget
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section
namespace PathPrinting.Balls

structure Base where
  val : ℝ
  large : 200000 ≤ val

structure Base.Cost (X : Base) (x : ℝ) (k : ℕ) : Prop where
  nonneg : 0 ≤ x
  le : x ≤ X.val^k

theorem Base.one (X : Base) : 1 ≤ X.val := by
  have := X.large
  linarith

theorem Base.two (X : Base) : 2 ≤ X.val := by
  have := X.large
  linarith

theorem Base.const (X : Base) {x : ℝ} (h : 0 ≤ x) (hu : x ≤ 200000) :
    X.Cost x 1 := by
  refine ⟨h, ?_⟩
  simpa using hu.trans X.large

theorem Base.unit (X : Base) : X.Cost 1 0 := by
  exact ⟨by norm_num, by simp⟩

namespace Base.Cost

variable {X : Base} {x y : ℝ} {a b : ℕ}

theorem raise (h : X.Cost x a) (hab : a ≤ b) : X.Cost x b := by
  exact ⟨h.nonneg, h.le.trans (pow_le_pow_right₀ X.one hab)⟩

theorem mono (h : X.Cost x a) (hy : 0 ≤ y) (hle : y ≤ x) : X.Cost y a :=
  ⟨hy, hle.trans h.le⟩

theorem mul (h : X.Cost x a) (g : X.Cost y b) : X.Cost (x*y) (a+b) := by
  refine ⟨mul_nonneg h.nonneg g.nonneg, ?_⟩
  rw [pow_add]
  exact mul_le_mul h.le g.le g.nonneg (pow_nonneg (le_trans (by norm_num) X.one) _)

theorem add (h : X.Cost x a) (g : X.Cost y b) :
    X.Cost (x+y) (max a b + 1) := by
  have hx := (h.raise (le_max_left a b)).le
  have hy := (g.raise (le_max_right a b)).le
  have hp : 0 ≤ X.val ^ max a b := pow_nonneg (le_trans (by norm_num) X.one) _
  refine ⟨add_nonneg h.nonneg g.nonneg, ?_⟩
  rw [pow_add, pow_one]
  nlinarith [X.two]

theorem pow (h : X.Cost x a) (m : ℕ) : X.Cost (x^m) (a*m) := by
  refine ⟨pow_nonneg h.nonneg _, ?_⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ h.nonneg h.le m

theorem root (h : X.Cost x a) : X.Cost (Real.sqrt x) (a+1) := by
  have hs : Real.sqrt x ≤ x + 1 := by
    have hs0 := Real.sqrt_nonneg x
    have hs2 := Real.sq_sqrt h.nonneg
    nlinarith [sq_nonneg (Real.sqrt x - 1)]
  simpa using (h.add X.unit).mono (Real.sqrt_nonneg x) hs

theorem ceil (h : X.Cost x a) : X.Cost (⌈x⌉₊ : ℝ) (a+1) := by
  have hc : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one h.nonneg).le
  have hn : (0 : ℝ) ≤ ⌈x⌉₊ := Nat.cast_nonneg _
  simpa using (h.add X.unit).mono hn hc

end Base.Cost
end PathPrinting.Balls
