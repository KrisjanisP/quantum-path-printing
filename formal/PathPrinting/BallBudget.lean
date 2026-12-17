module

public import PathPrinting.BallRadii

@[expose] public section
noncomputable section
namespace PathPrinting.Balls

theorem threshold_lower {b A : ℕ} {α : ℝ} (hb : 1 ≤ b) (hA : b ≤ A)
    (ha : 0 < α) (ha' : α ≤ 1) :
    α^2/(10000*(A:ℝ)^3) ≤ threshold b A α := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hA' : (b:ℝ) ≤ A := by exact_mod_cast hA
  have hAp : (0:ℝ) < A := by linarith
  have hg : (gapSize b:ℝ) ≤ 5*A := by
    unfold gapSize
    push_cast
    linarith
  have hgpos : (0:ℝ) < gapSize b := by
    unfold gapSize
    positivity
  have hsum : (gapSize b:ℝ) + boundaryRadius b ≤ 11*A := by
    unfold gapSize boundaryRadius
    push_cast
    linarith
  let r : ℝ := (1+α/4)/(1+α/2)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r ≤ 1 := by
    dsimp [r]
    apply (div_le_one (by linarith : 0 < 1+α/2)).2
    linarith
  have hs : Real.sqrt r ≤ 1 := by
    exact Real.sqrt_le_one.mpr hr1
  have hs0 := Real.sqrt_nonneg r
  have hs2 := Real.sq_sqrt hr0
  have hr : α/6 ≤ 1-r := by
    dsimp [r]
    have hd : 0 < 1+α/2 := by linarith
    have hh : (1+α/4)/(1+α/2) ≤ 1-α/6 := by
      apply (div_le_iff₀ hd).2
      nlinarith
    linarith
  have hn : α/12 ≤ nu α := by
    change α/12 ≤ 1-Real.sqrt r
    nlinarith
  have hnu : 0 ≤ nu α := by linarith
  have hsq : (α/12)^2 ≤ (nu α)^2 := by nlinarith
  have hm : (minimumLength b α:ℝ) ≤ 1101*A/α := by
    have hc : (minimumLength b α:ℝ) < 100*((gapSize b:ℝ)+boundaryRadius b)/α+1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hd : 100*((gapSize b:ℝ)+boundaryRadius b)/α ≤ 1100*A/α := by
      apply div_le_div_of_nonneg_right _ ha.le
      linarith
    have : 1 ≤ A/α := (le_div_iff₀ ha).2 (by linarith)
    calc
      (minimumLength b α:ℝ) ≤ 1100*A/α+1 := by linarith
      _ ≤ 1100*A/α+A/α := by linarith
      _ = 1101*A/α := by ring
  unfold threshold
  apply le_min
  · unfold middleRate
    apply (div_le_div_iff₀ (by positivity : 0 < 10000*(A:ℝ)^3)
      (by positivity : 0 < 8*(gapSize b:ℝ)*(A:ℝ)^2)).2
    have hmul := mul_le_mul_of_nonneg_right hg (show 0 ≤ α^2*(A:ℝ)^2 by positivity)
    have hmul2 := mul_le_mul_of_nonneg_right hsq (show 0 ≤ (A:ℝ)^3 by positivity)
    ring_nf at hmul hmul2 ⊢
    have hp : 0 ≤ α^2*(A:ℝ)^3 := by positivity
    linarith only [hmul, hmul2, hp]
  · have hmp : (0:ℝ) < minimumLength b α := by
      unfold minimumLength
      exact_mod_cast (Nat.ceil_pos.mpr (show 0 < 100*((gapSize b:ℝ)+boundaryRadius b)/α by positivity))
    apply (div_le_div_iff₀ (by positivity : 0 < 10000*(A:ℝ)^3)
      (by positivity : 0 < (A:ℝ)*minimumLength b α)).2
    have hm' := (le_div_iff₀ ha).mp hm
    have hα2 : α^2 ≤ α := by nlinarith
    have hprod := mul_le_mul_of_nonneg_left hm' (show 0 ≤ α*(A:ℝ) by positivity)
    have hprod2 := mul_le_mul_of_nonneg_right hα2 (show 0 ≤ (A:ℝ)^2 by positivity)
    nlinarith [sq_nonneg ((A:ℝ)-1)]

theorem fraction_lower {b A : ℕ} {α γ : ℝ} (hb : 1 ≤ b) (hA : b ≤ A)
    (ha : 0 < α) (ha' : α ≤ 1) (h : threshold b A α < 2*γ) :
    α^4/(4096*20000^2*(A:ℝ)^6) ≤ fraction γ := by
  have hAp : (0:ℝ) < A := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < b) hA)
  have hl := threshold_lower hb hA ha ha'
  have hx : α^2/(20000*(A:ℝ)^3) ≤ γ := by
    have he : α^2/(10000*(A:ℝ)^3) = 2*(α^2/(20000*(A:ℝ)^3)) := by ring
    rw [he] at hl
    linarith
  have hx0 : 0 ≤ α^2/(20000*(A:ℝ)^3) := by positivity
  have hs : (α^2/(20000*(A:ℝ)^3))^2 ≤ γ^2 := by nlinarith
  unfold fraction
  have he : α^4/(4096*20000^2*(A:ℝ)^6) =
      (α^2/(20000*(A:ℝ)^3))^2/4096 := by
    field_simp
  rw [he]
  exact div_le_div_of_nonneg_right hs (by norm_num)

end PathPrinting.Balls
