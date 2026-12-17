module

public import PathPrinting.BandWidth

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical

/-- The measured width controls the true resistance with a factor-two
slack. The span cutoff also holds before a steering rejection. -/
theorem active_width {R n κ hat B D : ℝ} (hk : 0 < κ) (hk' : κ ≤ 1)
    (hB : 1 ≤ B) (hD : 100 ≤ κ*D) (he : |hat-R| ≤ κ*hat/8)
    (hr : R ≤ n) (ha : D*B < hat) :
    D*B/2 ≤ n ∧ κ/2*R ≤ κ*hat ∧ 100*B ≤ κ*hat ∧ 64 ≤ κ*hat := by
  have hDpos : 0 < D := by nlinarith
  have hBpos : 0 < B := by linarith
  have hhat : 0 < hat := by nlinarith [mul_pos hDpos hBpos]
  have hkh : κ*hat ≤ hat := by nlinarith [mul_nonneg (sub_nonneg.mpr hk') hhat.le]
  have he' := (abs_le.mp he).1
  have he'' := (abs_le.mp he).2
  have hR : hat/2 ≤ R := by linarith
  have hR' : R ≤ 2*hat := by linarith
  have hkR : κ*R ≤ κ*(2*hat) := mul_le_mul_of_nonneg_left hR' hk.le
  have hDB : 100*B ≤ κ*(D*B) := by nlinarith [mul_le_mul_of_nonneg_right hD hBpos.le]
  have hbound : κ*(D*B) ≤ κ*hat := mul_le_mul_of_nonneg_left (le_of_lt ha) hk.le
  exact ⟨by linarith, by linarith, hDB.trans hbound, by linarith⟩

theorem final_width {R n γ t hat B D a b B₀ : ℝ}
    (ht : 0 < t) (hb : 0 < b) (hD : 0 < D) (hB : B₀ ≤ B) (h0 : 128 ≤ b*B₀)
    (hdef : b = t*a/128) (hl : a*B ≤ hat) (hu : hat ≤ D*B)
    (hr : R/2 ≤ hat) (hn : γ*n ≤ R) :
    64 ≤ b*B ∧ 128*(b*B) ≤ t*hat ∧ b*γ/(2*D)*n ≤ b*B := by
  have hbB : 128 ≤ b*B := le_trans h0 (mul_le_mul_of_nonneg_left hB hb.le)
  have htbound := mul_le_mul_of_nonneg_left hl ht.le
  have hn' : γ*n ≤ 2*(D*B) := by linarith
  have hbn := mul_le_mul_of_nonneg_left hn' hb.le
  constructor
  · linarith
  constructor
  · nlinarith [htbound]
  · rw [show b*γ/(2*D)*n = (b*(γ*n))/(2*D) by ring]
    apply (div_le_iff₀ (show 0 < 2*D by positivity)).2
    nlinarith [hbn]

theorem skip_or_jump {γ t n B : ℝ} (hg : 0 < γ) (hg' : γ ≤ 1) (ht : t ≤ 1)
    (hb : 0 ≤ B) (h : n ≤ 6*(t*(γ^2/2^14)/128)*B ∨ γ*n ≤ 2*(γ^2/2^14)*B) :
    n ≤ γ*B/8192 := by
  have hγ2 : γ^2 ≤ γ := by nlinarith
  have hγ2B := mul_le_mul_of_nonneg_right hγ2 hb
  have hγ2non : 0 ≤ γ^2 := sq_nonneg γ
  have htbound := mul_le_mul_of_nonneg_right ht hγ2non
  have htboundB := mul_le_mul_of_nonneg_right htbound hb
  rcases h with hs | hj
  · norm_num at hs ⊢
    nlinarith
  · have hh : γ*n ≤ γ*(γ*B/8192) := by
      norm_num at hj ⊢
      nlinarith
    exact (mul_le_mul_iff_right₀ hg).mp hh

end PathPrinting.Electrical
