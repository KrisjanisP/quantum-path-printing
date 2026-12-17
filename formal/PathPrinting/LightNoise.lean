module

public import PathPrinting.LightStage

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical

namespace Rules
variable {R : Rules}

def extra (R : Rules) := 2*(2048*(4*R.D)/(R.γ*R.b)+1)

/-- Linear coefficient for a common ceiling on the calibration,
sampling and exhaustion errors. K counts *internal* scale tests. -/
def load (R : Rules) (K n : ℕ) :=
  ((K:ℝ)+5) + Nat.clog 2 (n+1)*(chargeBase R.γ (fractionFloor R.q) 4 1 + (K+5)) +
    R.extra + (K+3)

theorem Fit.extra_pos (hf : R.Fit) : 0 < R.extra := by
  have := hf.gamma
  have := hf.distance
  have := hf.band
  unfold extra
  positivity

theorem Fit.base_pos (hf : R.Fit) : 0 < chargeBase R.γ (fractionFloor R.q) 4 1 := by
  have := hf.gamma
  have := hf.fraction_pos
  unfold chargeBase
  positivity

theorem Fit.load_pos (hf : R.Fit) (K n : ℕ) : 0 < R.load K n := by
  have := hf.extra_pos
  have := hf.base_pos
  unfold load
  positivity

theorem Fit.noise {s e t : ℝ} (hf : R.Fit) (he : e ≤ 4*s) (ht : t ≤ s) :
    chargeBase R.γ (fractionFloor R.q) e t ≤ chargeBase R.γ (fractionFloor R.q) 4 1*s ∧
      R.finalLoss e t ≤ R.finalLoss 0 0 + R.extra*s := by
  have hg := hf.gamma
  have hk := hf.fraction_pos
  have hd := hf.distance
  have hb := hf.band
  constructor
  · have hh := div_le_div_of_nonneg_right he
      (by positivity : 0 ≤ R.γ^2*fractionFloor R.q)
    unfold chargeBase
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh,ht]
  · have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he hd.le)
      (by positivity : 0 ≤ R.γ*R.b)
    unfold finalLoss extra
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh,ht]

end Rules

namespace Dial
variable {V : Type} {C : Dial V} {R : Rules} {m n : ℕ} {s : ℝ}

theorem budget_of_noise (hp : C.Precise R) (hf : R.Fixed) (hs : 0 < s)
    (he : C.err ≤ 4*s) (hη : C.P.η ≤ s) (ht : R.tail m ≤ s)
    (hl : R.load C.K n*s ≤ R.rate/8) : C.Budget R m n := by
  have hr : C.readRisk ≤ ((C.K:ℝ)+5)*s := by
    unfold readRisk heightRisk
    linarith only [hη,mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg C.K)]
  have hend : C.endRisk ≤ ((C.K:ℝ)+3)*s := by
    unfold endRisk heightRisk
    linarith only [hη,mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg C.K)]
  obtain ⟨hb,hf'⟩ := hf.fit.noise he ht
  have hsum := mul_le_mul_of_nonneg_left (add_le_add hb hr) (Nat.cast_nonneg (Nat.clog 2 (n+1)))
  have hoff : C.overhead R m n ≤
      (((C.K:ℝ)+5) + Nat.clog 2 (n+1)*(chargeBase R.γ (fractionFloor R.q) 4 1 +
        ((C.K:ℝ)+5)))*s := by unfold overhead; linarith only [hr,hsum]
  have hr1 : R.rate ≤ 1/2 := by unfold Rules.rate rejectRate; linarith [hf.fit.cap]
  have hpos := hf.fit.extra_pos
  have hcb := hf.fit.base_pos
  have ho : C.overhead R m n ≤ R.rate/8 := by
    apply hoff.trans
    exact le_trans (mul_le_mul_of_nonneg_right
      ((le_add_of_nonneg_right hpos.le).trans (le_add_of_nonneg_right (by positivity))) hs.le) hl
  have hend' : C.endRisk ≤ R.rate/8 := by
    apply hend.trans
    exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hs.le) hl
  refine ⟨hp,?_,by linarith,?_⟩
  · unfold pathRisk
    linarith only [ho,hf.path,hr1]
  · unfold totalRisk stepRisk
    unfold Rules.load at hl
    linarith only [hoff,hf',hend,hl,hf.step]

end Dial
end PathPrinting.Electrical
