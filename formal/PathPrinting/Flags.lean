module

public import PathPrinting.Comparison

@[expose] public section

namespace PathPrinting.Comparison

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- The state after XORing the predicate `j ≠ 0` into a fresh zero flag. -/
def flagged {n : ℕ} [NeZero n] (v : Fin n → R) (flag : Bool) (j : Fin n) : R :=
  if flag = decide (j ≠ 0) then v j else 0

/-- A stage processes the largest remaining index. A raised flag freezes both
its comparison amplitude and all lower flags, which remain zero. -/
noncomputable def run (b : ℕ) (z : ℝ) (U : R) (H : Fin (2^b) → Fin (2^b) → ℝ) :
    (k : ℕ) → (Fin (2^b) → R) → (Fin k → Bool) → Fin (2^b) → R
  | 0, x, _, j => x j
  | k+1, x, f, j =>
    let v := mix H (gate (dyadicNumerator b z k) k U (mix H x))
    if f 0 then
      if ∀ i, Fin.tail f i = false then flagged v true j else 0
    else
      run b z U H k (flagged v false) (Fin.tail f) j

theorem mix_mul_right {n : ℕ} (H : Fin n → Fin n → ℝ) (x : Fin n → R) (M : R) :
    mix H (fun j => x j * M) = fun j => mix H x j * M := by
  funext i
  simp [mix, Finset.sum_mul]

omit [NormedAlgebra ℝ R] in
theorem gate_mul_right {n : ℕ} (m k : ℕ) (U M : R) (x : Fin n → R) :
    gate m k U (fun j => x j * M) = fun j => gate m k U x j * M := by
  funext j
  by_cases h : j.val < m <;> simp [gate, h, mul_assoc]

theorem stage_mul_right (b m k : ℕ) (U M : R)
    (H : Fin (2^b) → Fin (2^b) → ℝ) (x : Fin (2^b) → R) :
    mix H (gate m k U (mix H (fun j => x j * M))) =
      fun j => mix H (gate m k U (mix H x)) j * M := by
  rw [mix_mul_right, gate_mul_right, mix_mul_right]

omit [NormedAlgebra ℝ R] in
theorem flagged_false (b : ℕ) (v : Fin (2^b) → R) :
    flagged v false = fun j => (blank : Fin (2^b) → R) j * v 0 := by
  funext j
  by_cases h : j = 0 <;> simp [flagged, blank, h]

omit [NormedAlgebra ℝ R] in
/-- The failed branch keeps exactly the nonzero comparison amplitudes. -/
theorem flagged_true (b : ℕ) (v : Fin (2^b) → R) (j : Fin (2^b)) :
    flagged v true j = if j ≠ 0 then v j else 0 := by
  by_cases h : j = 0 <;> simp [flagged, h]

/-- After failure, lower flags remain blank and no lower stage is applied. -/
theorem run_failure (b k : ℕ) (z : ℝ) (U : R)
    (H : Fin (2^b) → Fin (2^b) → ℝ) (x : Fin (2^b) → R)
    (f : Fin (k+1) → Bool) (hf : f 0 = true) (j : Fin (2^b)) :
    run b z U H (k+1) x f j =
      if ∀ i, Fin.tail f i = false then
        flagged (mix H (gate (dyadicNumerator b z k) k U (mix H x))) true j
      else 0 := by
  simp [run, hf]

theorem run_success (b k : ℕ) (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) (U M : R)
    (H : Fin (2^b) → Fin (2^b) → ℝ)
    (hrow : ∀ j, H 0 j = 1 / Real.sqrt ((2:ℝ)^b))
    (hcol : ∀ j, H j 0 = 1 / Real.sqrt ((2:ℝ)^b)) :
    run b z U H k (fun j => (blank : Fin (2^b) → R) j * M) (fun _ => false) 0 =
      Geometric.roundedProduct U (Geometric.dyadicWeight b z) k * M := by
  induction k generalizing M with
  | zero => simp [run, blank, Geometric.roundedProduct]
  | succ k ih =>
    simp only [run, Bool.false_eq_true, ↓reduceIte]
    rw [flagged_false]
    change run b z U H k _ (fun _ => false) 0 = _
    rw [ih]
    rw [stage_mul_right]
    dsimp only
    rw [dyadic_zero_block b k z hz hz1 U H hrow hcol]
    simp [Geometric.roundedProduct, mul_assoc]

theorem run_success_error {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [NormOneClass R] [CompleteSpace R] (b k : ℕ) (z : ℝ) (hz : 0 ≤ z) (hz1 : z < 1)
    (U : R) (hU : ‖U‖ ≤ 1) (H : Fin (2^b) → Fin (2^b) → ℝ)
    (hrow : ∀ j, H 0 j = 1 / Real.sqrt ((2:ℝ)^b))
    (hcol : ∀ j, H j 0 = 1 / Real.sqrt ((2:ℝ)^b)) :
    ‖Geometric.inverseAverage z U - run b z U H k (blank : Fin (2^b) → R) (fun _ => false) 0‖ ≤
      2 * z^(2^k) + 4 * ((2:ℝ)^k - 1) / 2^b := by
  have h := run_success b k z hz (le_of_lt hz1) U 1 H hrow hcol
  simp only [mul_one] at h
  rw [h]
  exact Geometric.inverseAverage_dyadic_error b z hz hz1 U hU k

theorem walk_steps (k : ℕ) : ∑ i ∈ Finset.range k, 2^i = 2^k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have hp : 0 < 2^k := by positivity
    omega

end PathPrinting.Comparison
