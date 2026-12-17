module

public import PathPrinting.LightBudget

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical

theorem light_counts {q r ε : ℝ} (hq : 0 < q) (hr : 0 < r) (he : 0 < ε)
    (K : ℕ) :
    ∃ (δ : ℝ) (n k : ℕ), 0 < δ ∧ 1 ≤ q*n ∧
      Real.log (4/δ) ≤ 2*(n:ℝ)*(q/16)^2 ∧ 0 < k ∧
      Real.log (2/δ) ≤ 2*(k:ℝ)*(r/4)^2 ∧
      ((K:ℝ)+2+2*n)*δ ≤ ε/2 := by
  let a : ℝ := (q/16)^2
  let b : ℝ := (r/4)^2
  have ha : 0 < a := sq_pos_of_pos (div_pos hq (by norm_num))
  have hb : 0 < b := sq_pos_of_pos (div_pos hr (by norm_num))
  let C : ℝ := 1/q + 1 + 4/a
  have hC : 0 < C := by dsimp [C]; positivity
  let D : ℝ := (K:ℝ) + 2 + 2*C
  have hD : 0 < D := by dsimp [D]; positivity
  let t : ℝ := min 1 (ε/(2*D))
  have ht : 0 < t := lt_min (by norm_num) (div_pos he (by positivity))
  have ht1 : t ≤ 1 := min_le_left _ _
  have htD : D*t ≤ ε/2 := by
    have htbound : t ≤ ε/(2*D) := min_le_right _ _
    have hmul := mul_le_mul_of_nonneg_left htbound (le_of_lt hD)
    have hid : D * (ε / (2 * D)) = ε/2 := by
      field_simp
    exact hid ▸ hmul
  let δ : ℝ := t^2
  have hd : 0 < δ := sq_pos_of_pos ht
  have hlog : Real.log (4/δ) ≤ 4/t := by
    have hpow : 4/δ = (2/t)^2 := by
      dsimp [δ]
      field_simp
      norm_num
    rw [hpow, Real.log_pow]
    have h := Real.log_le_sub_one_of_pos (div_pos (show (0:ℝ) < 2 by norm_num) ht)
    have hid : (4:ℝ)/t = 2*(2/t) := by ring
    norm_num
    linarith
  have hlog0 : 0 ≤ Real.log (4/δ) := by
    apply Real.log_nonneg
    dsimp [δ]
    have : t^2 ≤ 1 := by nlinarith
    rw [le_div_iff₀ (sq_pos_of_pos ht)]
    linarith
  let x : ℝ := 1/q + Real.log (4/δ)/(2*a)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  let n : ℕ := ⌈x⌉₊
  have hn : x ≤ (n:ℝ) := Nat.le_ceil x
  have hnup : (n:ℝ) ≤ x+1 := le_of_lt (Nat.ceil_lt_add_one hx)
  let y : ℝ := Real.log (2/δ)/(2*b)
  let k : ℕ := 1 + ⌈y⌉₊
  have hk : y ≤ (k:ℝ) := by
    have := Nat.le_ceil y
    dsimp [k]
    push_cast
    linarith
  have hnqt : (n:ℝ)*t^2 ≤ C*t := by
    have ht2 : t^2 ≤ t := by nlinarith
    have hlogt : Real.log (4/δ)*t ≤ 4 := by
      have := mul_le_mul_of_nonneg_right hlog (le_of_lt ht)
      have : (4/t)*t = 4 := by field_simp
      nlinarith
    have hratio : (Real.log (4/δ)/(2*a))*t^2 ≤ (4/a)*t := by
      have : 0 ≤ t := le_of_lt ht
      have : 0 ≤ 1/a := by positivity
      have h := mul_le_mul_of_nonneg_right hlogt (show 0 ≤ t/(2*a) by positivity)
      field_simp at h ⊢
      nlinarith
    have hbase : 0 ≤ 1/q+1 := by positivity
    have := mul_le_mul_of_nonneg_left ht2 hbase
    have := mul_le_mul_of_nonneg_right hnup (sq_nonneg t)
    dsimp [x, C] at *
    nlinarith
  refine ⟨δ,n,k,hd,?_,?_,?_,?_,?_⟩
  · have : 1/q ≤ (n:ℝ) := by
      dsimp [x] at hn
      have hh : 0 ≤ Real.log (4/δ)/(2*a) := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left this (le_of_lt hq)
    have : q*(1/q) = 1 := by field_simp
    nlinarith
  · have : Real.log (4/δ)/(2*a) ≤ (n:ℝ) := by
      dsimp [x] at hn
      have hh : 0 ≤ 1/q := by positivity
      linarith
    have := (div_le_iff₀ (show 0 < 2*a by positivity)).mp this
    dsimp [a] at *
    nlinarith
  · dsimp [k]; omega
  · have := (div_le_iff₀ (show 0 < 2*b by positivity)).mp hk
    dsimp [y, b] at *
    nlinarith
  · have hsmall : t^2 ≤ t := by nlinarith
    have hKn : 0 ≤ (K:ℝ)+2 := by positivity
    have := mul_le_mul_of_nonneg_left hsmall hKn
    dsimp [δ, D] at *
    nlinarith

end PathPrinting.Electrical
