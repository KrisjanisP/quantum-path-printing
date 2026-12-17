module

public import PathPrinting.BandProfile

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical

variable {g : ℕ → ℝ} {n i j k : ℕ} {r z w : ℝ}

theorem Profile.loop_order (p : Profile g n r) (hw : 64 ≤ w)
    (hd : (n : ℝ) - r ≤ w/100) (hl : Hit g n (z-2*w) w i)
    (hr : Hit g n (z+w) w j) :
    i < j ∧ (j : ℝ) - i ≤ 6*w := by
  have hb₁ := hl.bounds
  have hb₂ := hr.bounds
  have hij : i < j := by
    by_contra h
    have hji : j ≤ i := Nat.le_of_not_gt h
    have hc : (j : ℝ) ≤ i := by exact_mod_cast hji
    have hlep := p.loss j i hji hl.1
    linarith
  have hlep := p.loss i j hij.le hr.1
  constructor
  · exact hij
  · linarith

theorem Profile.surround (p : Profile g n r) (hw : 64 ≤ w)
    (hd : (n : ℝ) - r ≤ w/100) (hl : Hit g n (z-2*w) w i)
    (hr : Hit g n (z+w) w j) (hk : k ≤ n)
    (hz : |z-g k| ≤ w/8) :
    i < k ∧ k < j ∧ 3*w/4 ≤ (k : ℝ)-i ∧ (k : ℝ)-i ≤ 3*w ∧
      3*w/4 ≤ (j : ℝ)-k ∧ (j : ℝ)-k ≤ 3*w := by
  have hb₁ := hl.bounds
  have hb₂ := hr.bounds
  have hz' := abs_le.mp hz
  have hik : i < k := by
    by_contra h
    have hki : k ≤ i := Nat.le_of_not_gt h
    have hc : (k : ℝ) ≤ i := by exact_mod_cast hki
    have hp := p.loss k i hki hl.1
    linarith
  have hkj : k < j := by
    by_contra h
    have hjk : j ≤ k := Nat.le_of_not_gt h
    have hc : (j : ℝ) ≤ k := by exact_mod_cast hjk
    have hp := p.loss j k hjk hk
    linarith
  have hp₁ := p.loss i k hik.le hk
  have hp₂ := p.loss k j hkj.le hr.1
  refine ⟨hik, hkj, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem steering_internal {t hat r z w : ℝ}
    (hw : 64 ≤ w) (hs : 128*w ≤ t*hat) (he : |hat-r| ≤ w/8)
    (hl : t*hat ≤ z) (hu : z ≤ (1-t)*hat) :
    Internal r (z-2*w) w ∧ Internal r (z+w) w := by
  have he' := abs_le.mp he
  constructor <;> constructor <;> linarith

end PathPrinting.Electrical
