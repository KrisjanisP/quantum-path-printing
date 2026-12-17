module

public import PathPrinting.Dyadic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace PathPrinting.Comparison

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

def mix {n : ℕ} (H : Fin n → Fin n → ℝ) (x : Fin n → R) : Fin n → R :=
  fun i => ∑ j, H i j • x j

def blank {n : ℕ} [NeZero n] : Fin n → R :=
  fun j => if j = 0 then 1 else 0

def gate {n : ℕ} (m k : ℕ) (U : R) (x : Fin n → R) : Fin n → R :=
  fun j => if j.val < m then U^(2^k) * x j else x j

theorem mix_blank {n : ℕ} [NeZero n] (H : Fin n → Fin n → ℝ) (i : Fin n) :
    mix H (blank : Fin n → R) i = H i 0 • (1 : R) := by
  simp [mix, blank]

/-- The zero block only needs the zero row and column; orthogonality elsewhere
is not used in this calculation. -/
theorem zero_block (b m k : ℕ) (hm : m ≤ 2^b) (U : R)
    (H : Fin (2^b) → Fin (2^b) → ℝ)
    (hrow : ∀ j, H 0 j = 1 / Real.sqrt ((2:ℝ)^b))
    (hcol : ∀ j, H j 0 = 1 / Real.sqrt ((2:ℝ)^b)) :
    mix H (gate m k U (mix H (blank : Fin (2^b) → R))) 0 =
      Geometric.mixtureFactor U ((m:ℝ)/(2:ℝ)^b) k := by
  let c : ℝ := 1 / Real.sqrt ((2:ℝ)^b)
  have hn : (0:ℝ) < (2:ℝ)^b := by positivity
  have hc : c*c = 1/(2:ℝ)^b := by
    dsimp [c]
    have hs := Real.sq_sqrt (le_of_lt hn)
    have hs0 : Real.sqrt ((2:ℝ)^b) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hn)
    field_simp
    nlinarith
  have hblank : mix H (blank : Fin (2^b) → R) = fun j => c • (1:R) := by
    funext j
    rw [mix_blank, hcol]
  rw [hblank]
  simp only [mix, gate, hrow, smul_ite, mul_smul_comm, mul_one, smul_smul]
  change (∑ j : Fin (2^b), if j.val < m then (c*c) • U^(2^k) else (c*c) • (1:R)) = _
  rw [hc]
  let f : ℕ → R := fun j => if j < m then (1/(2:ℝ)^b) • U^(2^k) else (1/(2:ℝ)^b) • (1:R)
  change (∑ j : Fin (2^b), f j.val) = _
  rw [Fin.sum_univ_eq_sum_range, ← Nat.add_sub_of_le hm, Finset.sum_range_add]
  have hfirst : (∑ j ∈ Finset.range m, f j) = (m:ℝ) • ((1/(2:ℝ)^b) • U^(2^k)) := by
    calc
      _ = ∑ _j ∈ Finset.range m, (1/(2:ℝ)^b) • U^(2^k) := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [f, Finset.mem_range.mp hj]
      _ = _ := by simp [← Nat.cast_smul_eq_nsmul ℝ]
  have hlast : (∑ j ∈ Finset.range (2^b-m), f (m+j)) =
      ((2^b-m:ℕ):ℝ) • ((1/(2:ℝ)^b) • (1:R)) := by
    simp [f, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [hfirst, hlast, smul_smul, smul_smul]
  have hncast : (((2^b-m:ℕ):ℝ)) = (2:ℝ)^b - m := by
    rw [Nat.cast_sub hm, Nat.cast_pow]; norm_num
  rw [hncast]
  unfold Geometric.mixtureFactor
  have he : (((2:ℝ)^b - m) * (1/(2:ℝ)^b)) = 1 - (m:ℝ)/(2:ℝ)^b := by
    field_simp
  rw [he]
  have he' : (m:ℝ) * (1/(2:ℝ)^b) = (m:ℝ)/(2:ℝ)^b := by ring
  rw [he', add_comm]

noncomputable def dyadicNumerator (b : ℕ) (z : ℝ) (i : ℕ) : ℕ :=
  ⌊(Geometric.clockPower b z i / (1 + Geometric.clockPower b z i)) * (2:ℝ)^b⌋₊

theorem dyadicNumerator_le (b : ℕ) (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) (i : ℕ) :
    dyadicNumerator b z i ≤ 2^b := by
  have hx := Geometric.clockPower_bounds b z hz hz1 i
  have hp : 0 < 1 + Geometric.clockPower b z i := by linarith
  have hq : Geometric.clockPower b z i / (1 + Geometric.clockPower b z i) ≤ 1 :=
    (div_le_one hp).2 (by linarith)
  apply Nat.floor_le_of_le
  have hd : 0 ≤ (2:ℝ)^b := by positivity
  change _ ≤ (((2:ℕ)^b:ℕ):ℝ)
  rw [Nat.cast_pow]
  norm_num only [Nat.cast_ofNat]
  nlinarith

theorem dyadicNumerator_weight (b : ℕ) (z : ℝ) (i : ℕ) :
    (dyadicNumerator b z i : ℝ) / (2:ℝ)^b = Geometric.dyadicWeight b z i := rfl

theorem dyadic_zero_block (b k : ℕ) (z : ℝ) (hz : 0 ≤ z) (hz1 : z ≤ 1) (U : R)
    (H : Fin (2^b) → Fin (2^b) → ℝ)
    (hrow : ∀ j, H 0 j = 1 / Real.sqrt ((2:ℝ)^b))
    (hcol : ∀ j, H j 0 = 1 / Real.sqrt ((2:ℝ)^b)) :
    mix H (gate (dyadicNumerator b z k) k U (mix H (blank : Fin (2^b) → R))) 0 =
      Geometric.mixtureFactor U (Geometric.dyadicWeight b z k) k := by
  rw [← dyadicNumerator_weight]
  exact zero_block b _ k (dyadicNumerator_le b z hz hz1 k) U H hrow hcol

end PathPrinting.Comparison
