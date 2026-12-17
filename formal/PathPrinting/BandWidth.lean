module

public import PathPrinting.BandProfile

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical

def credit (L r : ℝ) := if L ≤ r then 16/(15*L)-1/(15*r) else 0

theorem credit_bounds {L : ℝ} (hL : 0 < L) (r : ℝ) :
    0 ≤ credit L r ∧ credit L r ≤ 16/(15*L) := by
  by_cases hr : L ≤ r
  · have hr' : 0 < r := lt_of_lt_of_le hL hr
    simp only [credit, hr, ↓reduceIte]
    constructor
    · have hL0 : 0 < 15 * L := by positivity
      have hr0 : 0 < 15 * r := by positivity
      field_simp
      nlinarith
    · have : 0 ≤ 1 / (15 * r) := by positivity
      linarith
  · simp only [credit, hr, ↓reduceIte]
    constructor <;> positivity

theorem credit_step {L r t : ℝ} (hL : 0 < L) (hr : L ≤ r)
    (ht : 16*t ≤ r) : 1/r + credit L t ≤ credit L r := by
  have hr' : 0 < r := lt_of_lt_of_le hL hr
  by_cases h : L ≤ t
  · have ht' : 0 < t := lt_of_lt_of_le hL h
    simp only [credit, hr, h, ↓reduceIte]
    have hp : 0 < r * t := mul_pos hr' ht'
    field_simp
    nlinarith
  · simp only [credit, hr, h, ↓reduceIte, add_zero]
    have hp : 0 < r * L := mul_pos hr' hL
    field_simp
    nlinarith

theorem loop_price {n r w B γ κ ε ξ : ℝ}
    (hr : 0 < r) (hw : 0 < w) (hg : 0 < γ) (hk : 0 < κ)
    (hb : 0 ≤ B) (he : 0 ≤ ε) (hd : n-r ≤ B)
    (hn : γ*n ≤ r) (hs : κ*r ≤ w) :
    2*(2048*((n-r)+ε*n)/(γ*w)+ξ) ≤
      (4096*B/(γ*κ))*(1/r) + (4096*ε/(γ^2*κ)+2*ξ) := by
  have hn' : n ≤ r / γ := (le_div_iff₀ hg).2 (by nlinarith)
  have hnum : (n-r)+ε*n ≤ B+ε*(r/γ) := by
    nlinarith [mul_le_mul_of_nonneg_left hn' he]
  have hnum0 : 0 ≤ B+ε*(r/γ) := by positivity
  have hden : 0 < γ*w := mul_pos hg hw
  have hden' : 0 < γ*(κ*r) := by positivity
  have hfrac : ((n-r)+ε*n)/(γ*w) ≤ (B+ε*(r/γ))/(γ*(κ*r)) := by
    calc
      _ ≤ (B+ε*(r/γ))/(γ*w) := div_le_div_of_nonneg_right hnum hden.le
      _ ≤ _ := div_le_div_of_nonneg_left hnum0 hden' (mul_le_mul_of_nonneg_left hs hg.le)
  have hidentity :
      2*(2048*((B+ε*(r/γ))/(γ*(κ*r)))+ξ) =
        (4096*B/(γ*κ))*(1/r) + (4096*ε/(γ^2*κ)+2*ξ) := by
    field_simp
    ring
  have hscaled : 2048*((n-r)+ε*n)/(γ*w) ≤
      2048*((B+ε*(r/γ))/(γ*(κ*r))) := by
    calc
      _ = 2048 * (((n-r)+ε*n)/(γ*w)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfrac (by norm_num)
  rw [← hidentity]
  linarith

end PathPrinting.Electrical
