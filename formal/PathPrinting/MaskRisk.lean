module

public import PathPrinting.MaskTapes

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin.Grid

variable {c : Grid} {h : ℕ}

theorem risk_le (hh : 8 ≤ h) (hn : c.n ≤ 2^h) (hw : c.w+1 ≤ 2^h)
    (hl : 2*c.cap ≤ 2^h) (ht : c.T = 32*h) (η : ℝ) :
    c.hazard η + (c.plan c.cap c.cap).lightRisk c.n c.δ ≤
      1/(2:ℝ)^(20*h) + (c.plan c.cap c.cap).calls*η := by
  let X : ℝ := 2^h
  have hX : 256 ≤ X := by
    change (256:ℝ) ≤ (2:ℝ)^h
    simpa only [show (2:ℝ)^8 = 256 by norm_num] using
      pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hh
  have hX₁ : 1 ≤ X := by linarith
  have hX₀ : 0 < X := by linarith
  have hp (i j : ℕ) (hij : i ≤ j) : X^i ≤ X^j := pow_le_pow_right₀ hX₁ hij
  have hd : 0 ≤ c.δ := by unfold δ; positivity
  have hn' : (c.n:ℝ) ≤ X := by dsimp only [X]; exact_mod_cast hn
  have hw' : (c.w:ℝ)+1 ≤ X := by dsimp only [X]; exact_mod_cast hw
  have hl' : 2*(c.cap:ℝ) ≤ X := by dsimp only [X]; exact_mod_cast hl
  have hc : (c.cap:ℝ) ≤ X := by linarith only [hl', Nat.cast_nonneg (α := ℝ) c.cap]
  have hw₃ : 3*(c.w:ℝ)+1 ≤ 3*X := by linarith
  have hw₅ : 5*(c.w:ℝ)+3 ≤ 5*X := by linarith
  have hpow (i j : ℕ) (hij : i ≤ j) : X^i*c.δ ≤ X^j*c.δ :=
    mul_le_mul_of_nonneg_right (hp i j hij) hd
  have hall (l : ℕ) (hle : (l:ℝ) ≤ X) : allRisk c.n c.w l c.δ ≤ 12*X^5*c.δ := by
    unfold allRisk pairRisk
    push_cast
    calc
      _ ≤ X*X*(X*((3*X)*(X*c.δ)) + (X*c.δ+X*c.δ)) := by gcongr
      _ = 3*(X^5*c.δ)+2*(X^3*c.δ) := by ring
      _ ≤ 12*X^5*c.δ := by
        linarith only [hpow 3 5 (by decide), show 0 ≤ X^5*c.δ by positivity]
  have hold := hall c.cap hc
  have hnew := hall (c.cap+c.cap) (by push_cast; linarith only [hl'])
  have hlight : (c.plan c.cap c.cap).lightRisk c.n c.δ ≤ 5*(X^3*c.δ) := by
    simp only [Plan.lightRisk, plan]
    push_cast
    calc
      _ ≤ X*((5*X)*(X*c.δ)) := by gcongr
      _ = 5*(X^3*c.δ) := by ring
  have hlarge :
      (c.n:ℝ)*allRisk c.n c.w (c.cap+c.cap) c.δ ≤ X*(12*X^5*c.δ) := by
    gcongr
    exact allRisk_nonneg hd
  have htotal : allRisk c.n c.w c.cap c.δ +
      ((c.n:ℝ)*allRisk c.n c.w (c.cap+c.cap) c.δ + allRisk c.n c.w (c.cap+c.cap) c.δ) +
      (c.plan c.cap c.cap).lightRisk c.n c.δ ≤ 64*X^6*c.δ := by
    linarith only [hold, hnew, hlight, hlarge, hpow 3 6 (by decide), hpow 5 6 (by decide),
      show 0 ≤ X^6*c.δ by positivity]
  have hδ : c.δ = 2/X^32 := by
    rw [δ, ht, Nat.mul_comm 32 h, pow_mul]
  have hcoef : 128*X^6 ≤ X^12 := by
    have h128 : 128 ≤ X^6 := (show 128 ≤ X by linarith).trans
      (by simpa only [pow_one] using hp 1 6 (by decide))
    rw [show (12:ℕ) = 6+6 by decide, pow_add]
    exact mul_le_mul_of_nonneg_right h128 (by positivity)
  have hdecay : 64*X^6*c.δ ≤ 1/(2:ℝ)^(20*h) := by
    calc
      _ = 128*X^6/X^32 := by rw [hδ]; ring
      _ ≤ X^12/X^32 := div_le_div_of_nonneg_right hcoef (by positivity)
      _ = 1/X^20 := by
        rw [show (32:ℕ) = 12+20 by decide, pow_add]
        field_simp
      _ = 1/(2:ℝ)^(20*h) := by
        dsimp only [X]
        rw [← pow_mul, Nat.mul_comm h 20]
  rw [hazard, Plan.error, enlargedRisk]
  change allRisk c.n c.w c.cap c.δ +
    ((c.n:ℝ)*allRisk c.n c.w (c.cap+c.cap) c.δ + allRisk c.n c.w (c.cap+c.cap) c.δ) +
    (c.plan c.cap c.cap).calls*η + (c.plan c.cap c.cap).lightRisk c.n c.δ ≤ _
  linarith only [htotal, hdecay]

theorem accurate_of_le (hh : 8 ≤ h) (hn : c.n ≤ 2^h) (hw : c.w+1 ≤ 2^h)
    (hl : 2*c.cap ≤ 2^h) (ht : c.T = 32*h) (η : ℝ)
    (he : (c.plan c.cap c.cap).calls*η ≤ 1/(2:ℝ)^(20*h)) :
    c.Accurate η ∧ c.hazard η ≤ 2/(2:ℝ)^(20*h) := by
  have hr := risk_le hh hn hw hl ht η
  have htotal : c.hazard η + (c.plan c.cap c.cap).lightRisk c.n c.δ ≤ 2/(2:ℝ)^(20*h) := by
    calc
      _ ≤ _ := hr
      _ ≤ 1/(2:ℝ)^(20*h) + 1/(2:ℝ)^(20*h) := add_le_add le_rfl he
      _ = _ := by rw [← add_div]; norm_num
  refine ⟨?_, ?_⟩
  · have hden : (8:ℝ) ≤ (2:ℝ)^(20*h) := by
      simpa only [show (2:ℝ)^3 = 8 by norm_num] using
        pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 3 ≤ 20*h by omega)
    have hbound : 2/(2:ℝ)^(20*h) ≤ 7/16 := by
      apply (div_le_iff₀ (by positivity)).2
      linarith only [hden]
    exact htotal.trans hbound
  · have hd : 0 ≤ c.δ := by unfold δ; positivity
    have hlight : 0 ≤ (c.plan c.cap c.cap).lightRisk c.n c.δ := by
      unfold Plan.lightRisk
      positivity
    linarith only [htotal, hlight]

end PathPrinting.Blocks.Thin.Grid
