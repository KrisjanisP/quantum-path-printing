module

public import PathPrinting.BandSteer

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical

variable {g : ℕ → ℝ} {n i j k : ℕ} {r r' z w t hat : ℝ}

theorem Profile.contract (p : Profile g n r) (hw : 64 ≤ w)
    (hd : (n : ℝ) - r ≤ w/100) (hl : Hit g n (z-2*w) w i)
    (hr : Hit g n (z+w) w j) (hs : w = t*hat/128)
    (ht : t ≤ 1) (hh : 0 < hat) (he : |hat-r| ≤ w/8)
    (hn : r' ≤ (j : ℝ)-i) : 16*r' ≤ r := by
  have ho := (p.loop_order hw hd hl hr).2
  have he' := abs_le.mp he
  have hm : t*hat ≤ hat := by nlinarith
  linarith

theorem Profile.renew (q : Profile g n r) (hk : k ≤ n)
    (hl : 3*w/4 ≤ (k : ℝ)) (hr : 3*w/4 ≤ (n : ℝ)-k)
    (hn : (n : ℝ) ≤ 6*w) (hd : (n : ℝ)-r ≤ w/100)
    (hw : 64 ≤ w) (ht : t ≤ 1/16) (ht0 : 0 ≤ t)
    (he : |hat-r| ≤ w/8) (hz : |z-g k| ≤ w/8) :
    t*hat ≤ z ∧ z ≤ (1-t)*hat := by
  have hp := q.loss 0 k (Nat.zero_le k) hk
  have hq := q.loss k n hk le_rfl
  have he' := abs_le.mp he
  have hz' := abs_le.mp hz
  have hhat : hat ≤ 49*w/8 := by linarith [hp.2, hq.2, q.start, q.finish]
  have hm : t*hat ≤ 49*w/128 := by
    nlinarith [mul_nonneg ht0 (sub_nonneg.mpr hhat),
      mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ w by linarith)]
  constructor <;> nlinarith [q.start, q.finish]

theorem Profile.initial (p : Profile g n r) (hk : k ≤ n)
    (hl : 16*t*(n : ℝ) ≤ (k : ℝ)+1)
    (hr : 16*t*(n : ℝ) ≤ (n : ℝ)-k)
    (hw : 64 ≤ w) (hs : 128*w ≤ t*hat)
    (ht : t ≤ 1/16) (ht0 : 0 < t)
    (he : |hat-r| ≤ w/8) (hz : |z-g k| ≤ w/8)
    (hd : (n : ℝ)-r ≤ w/100) :
    t*hat ≤ z ∧ z ≤ (1-t)*hat := by
  have hp := p.loss 0 k (Nat.zero_le k) hk
  have hq := p.loss k n hk le_rfl
  have hall := p.loss 0 n (Nat.zero_le n) le_rfl
  have he' := abs_le.mp he
  have hz' := abs_le.mp hz
  have hh : hat ≤ (n : ℝ)+w/8 := by linarith [hall.2, p.start, p.finish]
  have hm : t*hat ≤ t*(n : ℝ)+w/128 := by
    nlinarith [mul_nonneg (le_of_lt ht0) (sub_nonneg.mpr hh),
      mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ w by linarith)]
  constructor <;> nlinarith [p.start, p.finish]

end PathPrinting.Electrical
