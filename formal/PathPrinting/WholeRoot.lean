module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Sqrt

@[expose] public section
namespace PathPrinting.Electrical

/-- The least natural number whose square is at least `m`. -/
def ceilRoot (m : ℕ) : ℕ :=
  let r := m.sqrt
  if r ^ 2 = m then r else r + 1

theorem ceilRoot_le (m k : ℕ) : ceilRoot m ≤ k ↔ m ≤ k ^ 2 := by
  have hroot (h : m ≤ k ^ 2) : m.sqrt ≤ k := by
    simpa only [Nat.sqrt_eq'] using Nat.sqrt_le_sqrt h
  by_cases hs : m.sqrt ^ 2 = m
  · simp only [ceilRoot, hs, ite_true]
    exact ⟨fun h => hs ▸ Nat.pow_le_pow_left h 2, hroot⟩
  · simp only [ceilRoot, hs, ite_false]
    constructor
    · intro h
      exact (Nat.lt_succ_sqrt' m).le.trans (Nat.pow_le_pow_left h 2)
    · intro h
      apply Nat.succ_le_of_lt (lt_of_le_of_ne (hroot h) ?_)
      intro he
      apply hs
      exact le_antisymm (Nat.sqrt_le' m) (he.symm ▸ h)

theorem ceilRoot_eq (m : ℕ) : ceilRoot m = ⌈Real.sqrt (m : ℝ)⌉₊ := by
  have h (k : ℕ) : ⌈Real.sqrt (m : ℝ)⌉₊ ≤ k ↔ m ≤ k ^ 2 := by
    rw [Nat.ceil_le, Real.sqrt_le_iff]
    simp only [Nat.cast_nonneg, true_and, ← Nat.cast_pow, Nat.cast_le]
  exact le_antisymm ((ceilRoot_le m _).2 ((h _).1 le_rfl))
    ((h _).2 ((ceilRoot_le m _).1 le_rfl))

theorem scaledRoot_eq (a K M : ℕ) :
    1 + ceilRoot (a ^ 2 * (K * M)) = ⌈1 + (a : ℝ) * Real.sqrt ((K : ℝ) * M)⌉₊ := by
  rw [ceilRoot_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_mul,
    Real.sqrt_mul (sq_nonneg (a : ℝ)), Real.sqrt_sq (Nat.cast_nonneg a),
    add_comm (1 : ℝ), Nat.ceil_add_one
      (mul_nonneg (Nat.cast_nonneg a) (Real.sqrt_nonneg _))]
  exact Nat.add_comm _ _

end PathPrinting.Electrical
