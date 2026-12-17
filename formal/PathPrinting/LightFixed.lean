module

public import PathPrinting.FreshRun

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical

private theorem initial_bound {C D : ℝ} (hD : 0 < D)
    (hlarge : 32 * 8 * C / 15 ≤ D) :
    C * (16 / (15 * (D / 2))) ≤ 1 / 8 := by
  have h : 32 * 8 * C ≤ 15 * D := by linarith
  have hd : 0 < 15 * (D / 2) := by positivity
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hd).2
  nlinarith

private theorem positive_common_bound {a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    ∃ x : ℝ, 0 < x ∧ x ≤ a ∧ x ≤ b ∧ x ≤ c ∧ x ≤ d := by
  refine ⟨min a (min b (min c d)), ?_, ?_, ?_, ?_, ?_⟩
  · exact lt_min ha (lt_min hb (lt_min hc hd))
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

structure Rules.Fixed (R : Rules) : Prop where
  fit : R.Fit
  dyadic : ∃ k : ℕ, R.B₀ = 2^k
  path : chargeSlope 1 R.γ (fractionFloor R.q)*(16/(15*(R.D₀/2))) ≤ 1/8
  step : chargeSlope R.ξ R.γ (fractionFloor R.q)*(16/(15*(R.D₀/2))) +
    chargeSlope 1 R.γ (fractionFloor R.q)*(16/(15*R.D)) + R.finalLoss 0 0 ≤ R.rate/8

private theorem radius_bound {C P D : ℝ} (hd : 0 < D) (hp : 0 < P)
    (h : 16*32*C/(15*P) ≤ D) : C*(16/(15*D)) ≤ P/32 := by
  have hl := (div_le_iff₀ (by positivity : 0 < 15*P)).mp h
  rw [← mul_div_assoc]
  exact (div_le_iff₀ (by positivity : 0 < 15*D)).mpr (by linarith)

private theorem loss_bound {ξ γ b P : ℝ} (hg : 0 < γ) (hb : 0 < b)
    (h : ξ ≤ P/32*(γ*b)/4096) : 2*(2048*(ξ+0)/(γ*b)+0) ≤ P/32 := by
  rw [add_zero,add_zero,← mul_div_assoc]
  exact (div_le_iff₀ (by positivity : 0 < γ*b)).mpr (by linarith)

def startCutoff (q γ : ℝ) :=
  max 2 (max (100/(turn q/128)) (32*8*chargeSlope 1 γ (fractionFloor q)/15))

/-- Choose the large scale cutoff before the rejection probability,
then the radius, and finally the allowed local loss. The choices have
no dependence on the graph size or on the sampled bypass value. -/
theorem fixed_rules_start {q γ : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (hg : 0 < γ) (hg' : γ ≤ 1) :
    ∃ R : Rules, R.q = q ∧ R.γ = γ ∧ R.D₀ = startCutoff R.q R.γ ∧ R.Fixed := by
  have ht : 0 < turn q := by unfold turn; positivity
  have ht' : turn q ≤ 1/16 := by unfold turn; linarith
  let b := turn q*(γ^2/2^14)/128
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (128/b) (by norm_num : (1:ℝ) < 2)
  let B₀ := (2:ℝ)^k
  have hB : 0 < B₀ := by unfold B₀; positivity
  have hw : 128 ≤ b*B₀ := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hb).mp hk).le
  let C := chargeSlope 1 γ (fractionFloor q)
  let D₀ := max 2 (max (100/(turn q/128)) (32*8*C/15))
  have hd : 2 ≤ D₀ := le_max_left _ _
  have hd' : 0 < D₀ := by linarith
  have hc : 100 ≤ turn q/128*D₀ := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < turn q/128)).mp
      ((le_max_left _ _).trans (le_max_right _ _))
  have hc' : C*(16/(15*(D₀/2))) ≤ 1/8 := initial_bound hd'
    ((le_max_right _ _).trans (le_max_right _ _))
  let P := rejectRate γ (b*γ/(2*D₀))
  have hP : 0 < P := by unfold P rejectRate passageRate; positivity
  let D := max (2*D₀/γ) (16*32*C/(15*P))
  have hD : 0 < D := lt_of_lt_of_le (by positivity : 0 < 2*D₀/γ) (le_max_left _ _)
  have hrad : C*(16/(15*D)) ≤ P/32 := radius_bound hD hP (le_max_right _ _)
  let M := B₀*(8*(16*(D*B₀)/γ)+D*B₀)
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨ξ,hx,hx₁,hx₂,hx₃,hx₄⟩ := positive_common_bound
    (by positivity : 0 < b/100) (by positivity : 0 < 1/M)
    (by positivity : 0 < P/32) (by positivity : 0 < P/32*(γ*b)/4096)
  let R : Rules := ⟨q,γ,D₀,B₀,D,ξ,0,1⟩
  have hfit : R.Fit := by
    refine ⟨ht,ht',hg,hg',hc,hw,le_max_left _ _,hx,hx₁,?_⟩
    rw [mul_assoc]
    exact (le_div_iff₀ hM).mp hx₂
  have hlast : R.finalLoss 0 0 ≤ P/32 := by
    unfold Rules.finalLoss
    rw [zero_mul]
    exact loss_bound hg hb hx₄
  have hlocal : chargeSlope ξ γ (fractionFloor q)*(16/(15*(D₀/2))) ≤ P/32 := by
    rw [show chargeSlope ξ γ (fractionFloor q) = ξ*C by unfold C chargeSlope; ring,mul_assoc]
    exact (mul_le_of_le_one_right hx.le (show C*(16/(15*(D₀/2))) ≤ 1 by linarith)).trans hx₃
  refine ⟨R,rfl,rfl,rfl,hfit,⟨k,rfl⟩,hc',?_⟩
  change chargeSlope ξ γ (fractionFloor q)*(16/(15*(D₀/2))) +
    C*(16/(15*D)) + R.finalLoss 0 0 ≤ P/8
  linarith only [hlocal,hrad,hlast,hP]

theorem fixed_rules {q γ : ℝ} (hq : 0 < q) (hq' : q ≤ 1) (hg : 0 < γ) (hg' : γ ≤ 1) :
    ∃ R : Rules, R.q = q ∧ R.γ = γ ∧ R.Fixed := by
  obtain ⟨R,hq,hγ,_,hf⟩ := fixed_rules_start hq hq' hg hg'
  exact ⟨R,hq,hγ,hf⟩

/-- Confidence and batch length do not enter any geometric hypothesis. -/
theorem Rules.Fixed.schedule {R : Rules} (h : R.Fixed) (u b : ℕ) :
    ({R with confidence := u, batches := b} : Rules).Fixed := by
  cases R
  rcases h with ⟨⟨a,b,c,d,e,f,g,i,j,k⟩,l,m,n⟩
  exact ⟨⟨a,b,c,d,e,f,g,i,j,k⟩,l,m,n⟩

end PathPrinting.Electrical
