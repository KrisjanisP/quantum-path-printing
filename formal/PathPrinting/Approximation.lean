module

public import PathPrinting.Geometric
public import Mathlib.Analysis.Normed.Algebra.Basic
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace PathPrinting.Geometric

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [NormOneClass R]

theorem resolvent_norm_le_one (z : ℝ) (hz : 0 ≤ z) (hz1 : z < 1)
    (U G : R) (hU : ‖U‖ ≤ 1)
    (hG : G = (1-z) • (1 : R) + z • (U * G)) : ‖G‖ ≤ 1 := by
  have h : ‖G‖ ≤ (1-z) + z * ‖G‖ := by
    calc
      ‖G‖ = ‖(1-z) • (1 : R) + z • (U * G)‖ := congrArg norm hG
      _ ≤ ‖(1-z) • (1 : R)‖ + ‖z • (U * G)‖ := norm_add_le _ _
      _ ≤ (1-z) + z * ‖G‖ := by
        simp only [norm_smul, Real.norm_eq_abs, norm_one, mul_one,
          abs_of_nonneg hz, abs_of_nonneg (by linarith : 0 ≤ 1-z)]
        gcongr
        calc
          ‖U * G‖ ≤ ‖U‖ * ‖G‖ := norm_mul_le _ _
          _ ≤ 1 * ‖G‖ := by gcongr
          _ = ‖G‖ := one_mul _
  nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_lt hz1)) (norm_nonneg G)]

omit [NormOneClass R] in
theorem resolvent_unroll (z : ℝ) (U G : R)
    (hG : G = (1-z) • (1 : R) + z • (U * G)) (n : ℕ) :
    G = (1-z) • weightedSum z U n + z^n • (U^n * G) := by
  induction n with
  | zero => simp [weightedSum]
  | succ n ih =>
    have ht : U^n * G = U^n * ((1-z) • (1 : R) + z • (U * G)) :=
      congrArg (fun x => U^n * x) hG
    calc
      G = (1-z) • weightedSum z U n + z^n • (U^n * G) := ih
      _ = (1-z) • weightedSum z U (n+1) + z^(n+1) • (U^(n+1) * G) := by
        rw [ht]
        simp only [weightedSum, Finset.sum_range_succ, smul_add, mul_add,
          mul_smul_comm, smul_smul, mul_one, pow_succ, mul_assoc]
        rw [mul_comm (z^n) (1-z)]
        rw [add_assoc]

theorem scalarSum_normalization (z : ℝ) (n : ℕ) :
    (1-z) * scalarSum z n = 1-z^n := by
  induction n with
  | zero => simp [scalarSum]
  | succ n ih =>
    simp only [scalarSum, Finset.sum_range_succ] at *
    rw [mul_add, ih, pow_succ]
    ring

def mixtureFactor (U : R) (p : ℝ) (i : ℕ) : R :=
  (1-p) • (1 : R) + p • U^(2^i)

def roundedProduct (U : R) (p : ℕ → ℝ) : ℕ → R
  | 0 => 1
  | k+1 => roundedProduct U p k * mixtureFactor U (p k) k

theorem mixtureFactor_norm_le_one (U : R) (hU : ‖U‖ ≤ 1) (p : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (i : ℕ) : ‖mixtureFactor U p i‖ ≤ 1 := by
  have hpow : ‖U^(2^i)‖ ≤ 1 := by
    calc
      ‖U^(2^i)‖ ≤ ‖U‖^(2^i) := norm_pow_le _ _
      _ ≤ 1 := by simpa using pow_le_one₀ (norm_nonneg U) hU
  calc
    ‖mixtureFactor U p i‖ ≤ ‖(1-p) • (1 : R)‖ + ‖p • U^(2^i)‖ := norm_add_le _ _
    _ ≤ (1-p) + p := by
      simp only [norm_smul, Real.norm_eq_abs, norm_one, mul_one,
        abs_of_nonneg hp, abs_of_nonneg (sub_nonneg.mpr hp1)]
      nlinarith [mul_nonneg hp (sub_nonneg.mpr hpow)]
    _ = 1 := by ring

theorem roundedProduct_norm_le_one (U : R) (hU : ‖U‖ ≤ 1) (p : ℕ → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (k : ℕ) : ‖roundedProduct U p k‖ ≤ 1 := by
  induction k with
  | zero => simp [roundedProduct]
  | succ k ih =>
    calc
      ‖roundedProduct U p (k+1)‖ ≤ ‖roundedProduct U p k‖ * ‖mixtureFactor U (p k) k‖ := norm_mul_le _ _
      _ ≤ 1 := by
        have hf := mixtureFactor_norm_le_one U hU (p k) (hp k).1 (hp k).2 k
        nlinarith [norm_nonneg (roundedProduct U p k), norm_nonneg (mixtureFactor U (p k) k),
          mul_nonneg (sub_nonneg.mpr ih) (norm_nonneg (mixtureFactor U (p k) k))]

omit [NormOneClass R] in
theorem mixtureFactor_sub (U : R) (p q : ℝ) (i : ℕ) :
    mixtureFactor U p i - mixtureFactor U q i = (p-q) • (U^(2^i) - 1) := by
  simp only [mixtureFactor, smul_sub, sub_smul]
  module

theorem mixtureFactor_sub_norm (U : R) (hU : ‖U‖ ≤ 1) (p q : ℝ) (i : ℕ) :
    ‖mixtureFactor U p i - mixtureFactor U q i‖ ≤ 2 * |p-q| := by
  rw [mixtureFactor_sub, norm_smul, Real.norm_eq_abs]
  have hpow : ‖U^(2^i)‖ ≤ 1 := le_trans (norm_pow_le _ _) (by simpa using pow_le_one₀ (norm_nonneg U) hU)
  have hsub : ‖U^(2^i) - 1‖ ≤ 2 := by
    calc
      ‖U^(2^i) - 1‖ ≤ ‖U^(2^i)‖ + ‖(1:R)‖ := norm_sub_le _ _
      _ ≤ 2 := by simp only [norm_one]; linarith
  nlinarith [mul_nonneg (abs_nonneg (p-q)) (sub_nonneg.mpr hsub)]

theorem roundedProduct_sub_norm (U : R) (hU : ‖U‖ ≤ 1) (p q : ℕ → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (k : ℕ) :
    ‖roundedProduct U p k - roundedProduct U q k‖ ≤
      2 * ∑ i ∈ Finset.range k, |p i - q i| := by
  induction k with
  | zero => simp [roundedProduct]
  | succ k ih =>
    rw [roundedProduct, roundedProduct, Finset.sum_range_succ, mul_add]
    have heq : roundedProduct U p k * mixtureFactor U (p k) k -
        roundedProduct U q k * mixtureFactor U (q k) k =
        (roundedProduct U p k - roundedProduct U q k) * mixtureFactor U (p k) k +
          roundedProduct U q k * (mixtureFactor U (p k) k - mixtureFactor U (q k) k) := by
      simp only [sub_mul, mul_sub]; abel
    rw [heq]
    have ha := roundedProduct_norm_le_one U hU q hq k
    have hb := mixtureFactor_norm_le_one U hU (p k) (hp k).1 (hp k).2 k
    have hc := mixtureFactor_sub_norm U hU (p k) (q k) k
    calc
      ‖_ + _‖ ≤ ‖(roundedProduct U p k - roundedProduct U q k) * mixtureFactor U (p k) k‖ +
          ‖roundedProduct U q k * (mixtureFactor U (p k) k - mixtureFactor U (q k) k)‖ := norm_add_le _ _
      _ ≤ ‖roundedProduct U p k - roundedProduct U q k‖ * ‖mixtureFactor U (p k) k‖ +
          ‖roundedProduct U q k‖ * ‖mixtureFactor U (p k) k - mixtureFactor U (q k) k‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 2 * ∑ i ∈ Finset.range k, |p i - q i| + 2 * |p k - q k| := by
        have hx := norm_nonneg (roundedProduct U p k - roundedProduct U q k)
        have hy := norm_nonneg (mixtureFactor U (p k) k - mixtureFactor U (q k) k)
        nlinarith [mul_nonneg hx (sub_nonneg.mpr hb), mul_nonneg hy (sub_nonneg.mpr ha)]

noncomputable def exactWeight (z : ℝ) (i : ℕ) : ℝ := z^(2^i) / (1 + z^(2^i))

theorem exactWeight_bounds (z : ℝ) (hz : 0 ≤ z) (i : ℕ) :
    0 ≤ exactWeight z i ∧ exactWeight z i ≤ 1 := by
  have h : 0 ≤ z^(2^i) := pow_nonneg hz _
  have hd : 0 < 1 + z^(2^i) := by linarith
  constructor
  · exact div_nonneg h (le_of_lt hd)
  · apply (div_le_one hd).2
    linarith

omit [NormOneClass R] in
theorem orderedProduct_eq_rounded (z : ℝ) (hz : 0 ≤ z) (U : R) (k : ℕ) :
    orderedProduct z U k = roundedProduct U (exactWeight z) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [orderedProduct, roundedProduct, ih, factor_eq z hz, mixtureFactor, exactWeight]

theorem orderedProduct_norm_le_one (z : ℝ) (hz : 0 ≤ z) (U : R) (hU : ‖U‖ ≤ 1) (k : ℕ) :
    ‖orderedProduct z U k‖ ≤ 1 := by
  rw [orderedProduct_eq_rounded z hz]
  exact roundedProduct_norm_le_one U hU _ (exactWeight_bounds z hz) k

theorem rounding_error (z : ℝ) (hz : 0 ≤ z) (U : R) (hU : ‖U‖ ≤ 1)
    (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (k : ℕ) :
    ‖roundedProduct U p k - orderedProduct z U k‖ ≤
      2 * ∑ i ∈ Finset.range k, |p i - exactWeight z i| := by
  rw [orderedProduct_eq_rounded z hz]
  exact roundedProduct_sub_norm U hU p _ hp (exactWeight_bounds z hz) k

theorem truncation_error (z : ℝ) (hz : 0 ≤ z) (hz1 : z < 1)
    (U G : R) (hU : ‖U‖ ≤ 1)
    (hG : G = (1-z) • (1 : R) + z • (U * G)) (k : ℕ) :
    ‖G - orderedProduct z U k‖ ≤ 2 * z^(2^k) := by
  let n := 2^k
  let P := orderedProduct z U k
  have hn : 0 < n := by dsimp [n]; positivity
  have hs : scalarSum z n ≠ 0 := ne_of_gt (scalarSum_pos z hz n hn)
  have hnz : 0 ≤ z^n := pow_nonneg hz n
  have hscale : (1 - z^n) * (scalarSum z n)⁻¹ = 1-z := by
    have h := scalarSum_normalization z n
    field_simp
    linarith
  have hP : P = (scalarSum z n)⁻¹ • weightedSum z U n := orderedProduct_eq z hz U k
  have hg := resolvent_unroll z U G hG n
  have hre : G = (1-z^n) • P + z^n • (U^n * G) := by
    rw [hP, smul_smul, hscale]
    exact hg
  have hdiff : G - P = z^n • (U^n * G - P) := by
    conv_lhs => lhs; rw [hre]
    rw [smul_sub, sub_smul, one_smul]
    abel
  have hgn := resolvent_norm_le_one z hz hz1 U G hU hG
  have hpn : ‖P‖ ≤ 1 := orderedProduct_norm_le_one z hz U hU k
  have hun : ‖U^n‖ ≤ 1 := le_trans (norm_pow_le _ _) (by simpa using pow_le_one₀ (norm_nonneg U) hU)
  have hterm : ‖U^n * G - P‖ ≤ 2 := by
    calc
      ‖U^n * G - P‖ ≤ ‖U^n * G‖ + ‖P‖ := norm_sub_le _ _
      _ ≤ ‖U^n‖ * ‖G‖ + ‖P‖ := add_le_add_left (norm_mul_le _ _) _
      _ ≤ 2 := by
        nlinarith [norm_nonneg (U^n), norm_nonneg G,
          mul_nonneg (norm_nonneg G) (sub_nonneg.mpr hun)]
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnz]
  nlinarith [mul_nonneg hnz (sub_nonneg.mpr hterm)]

theorem total_approximation_error (z : ℝ) (hz : 0 ≤ z) (hz1 : z < 1)
    (U G : R) (hU : ‖U‖ ≤ 1)
    (hG : G = (1-z) • (1 : R) + z • (U * G))
    (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (k : ℕ) :
    ‖G - roundedProduct U p k‖ ≤ 2 * z^(2^k) +
      2 * ∑ i ∈ Finset.range k, |p i - exactWeight z i| := by
  calc
    ‖G - roundedProduct U p k‖ ≤ ‖G - orderedProduct z U k‖ +
        ‖orderedProduct z U k - roundedProduct U p k‖ := by
      calc
        ‖G - roundedProduct U p k‖ = ‖(G - orderedProduct z U k) + (orderedProduct z U k - roundedProduct U p k)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    _ ≤ 2 * z^(2^k) + 2 * ∑ i ∈ Finset.range k, |p i - exactWeight z i| := by
      rw [norm_sub_rev (orderedProduct z U k) (roundedProduct U p k)]
      exact add_le_add (truncation_error z hz hz1 U G hU hG k) (rounding_error z hz U hU p hp k)

/-- The normalized inverse of `1 - z • U`. -/
noncomputable def inverseAverage (z : ℝ) (U : R) : R :=
  (1-z) • Ring.inverse (1 - z • U)

omit [NormOneClass R] in
theorem norm_smul_lt_one (z : ℝ) (hz : 0 ≤ z) (hz1 : z < 1)
    (U : R) (hU : ‖U‖ ≤ 1) : ‖z • U‖ < 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hz]
  nlinarith [norm_nonneg U, mul_nonneg hz (sub_nonneg.mpr hU)]

omit [NormOneClass R] in
theorem inverseAverage_resolvent [CompleteSpace R] (z : ℝ) (hz : 0 ≤ z) (hz1 : z < 1)
    (U : R) (hU : ‖U‖ ≤ 1) :
    inverseAverage z U = (1-z) • (1 : R) + z • (U * inverseAverage z U) := by
  have hu : IsUnit (1 - z • U) := isUnit_one_sub_of_norm_lt_one (norm_smul_lt_one z hz hz1 U hU)
  have hc := Ring.mul_inverse_cancel (1 - z • U) hu
  have hi : Ring.inverse (1 - z • U) = 1 + z • (U * Ring.inverse (1 - z • U)) := by
    simp only [sub_mul, one_mul, smul_mul_assoc] at hc
    exact sub_eq_iff_eq_add.mp hc
  unfold inverseAverage
  conv_lhs => arg 2; rw [hi]
  simp only [smul_add, mul_smul_comm, smul_smul]
  rw [mul_comm (1-z) z]

omit [NormOneClass R] in
theorem exists_resolvent [CompleteSpace R] (z : ℝ) (hz : 0 ≤ z) (hz1 : z < 1)
    (U : R) (hU : ‖U‖ ≤ 1) :
    ∃ G : R, G = (1-z) • (1 : R) + z • (U * G) :=
  ⟨inverseAverage z U, inverseAverage_resolvent z hz hz1 U hU⟩

theorem inverseAverage_approximation_error [CompleteSpace R] (z : ℝ) (hz : 0 ≤ z) (hz1 : z < 1)
    (U : R) (hU : ‖U‖ ≤ 1) (p : ℕ → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (k : ℕ) :
    ‖inverseAverage z U - roundedProduct U p k‖ ≤ 2 * z^(2^k) +
      2 * ∑ i ∈ Finset.range k, |p i - exactWeight z i| :=
  total_approximation_error z hz hz1 U (inverseAverage z U) hU
    (inverseAverage_resolvent z hz hz1 U hU) p hp k

end PathPrinting.Geometric
