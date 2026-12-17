module

public import PathPrinting.LightPlan
public import PathPrinting.LightClock

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Balls

variable {R : Rules} {g : ℕ} {β μ ε : ℝ}

/-- Fixed parameters precede the graph size, confidence target and all
random outcomes. The positive rate is the abstention threshold. -/
theorem light_constants_start (hb : 0 < β) (hm : 0 < μ) (hm' : μ ≤ 1) :
    ∃ (R : Rules) (g : ℕ), R.Fixed ∧ R.γ = (1/2:ℝ)^g ∧
      R.γ ≤ β/(32+33*β) ∧ R.q = quota μ R.γ ∧
      R.D₀ = startCutoff R.q R.γ ∧ 0 < lightRate R.q R.D R.ξ := by
  obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one
    (by positivity : 0 < β/(32+33*β)) (by norm_num : (1/2:ℝ) < 1)
  let γ := (1/2:ℝ)^j
  have hg : 0 < γ := by unfold γ; positivity
  have hu : γ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hq : 0 < quota μ γ := by unfold quota; positivity
  have hq' : quota μ γ ≤ 1 := by
    unfold quota
    linarith [mul_le_of_le_one_left hg.le hm']
  obtain ⟨R,hr,hγ,hd,hf⟩ := fixed_rules_start hq hq' hg hu
  exact ⟨R,j,hf,hγ,hγ.le.trans hj.le,by rw [hr,hγ],hd,
    lightRate_pos hf.fit.distance.le hf.fit.loss hf.fit.quota_pos⟩

theorem light_constants (hb : 0 < β) (hm : 0 < μ) (hm' : μ ≤ 1) :
    ∃ (R : Rules) (g : ℕ), R.Fixed ∧ R.γ = (1/2:ℝ)^g ∧
      R.γ ≤ β/(32+33*β) ∧ R.q = quota μ R.γ ∧ 0 < lightRate R.q R.D R.ξ := by
  obtain ⟨R,g,hf,hγ,hb,hq,_,hl⟩ := light_constants_start hb hm hm'
  exact ⟨R,g,hf,hγ,hb,hq,hl⟩

/-- The plan depends only on public bounds and fixed parameters. The
tariffs do not enter any parameter or confidence inequality. -/
theorem fine_plan (hf : R.Fixed) (hg : R.γ = (1/2:ℝ)^g)
    {u : ℝ} (hu : 0 < u) (he : 0 < ε) (n : ℕ) (M : ℝ) (draw run : ℕ) :
    ∃ A : Kit, A.Fits R M ε ∧ A.b.n = n ∧ A.b.drawPrice = draw ∧ A.b.runPrice = run ∧
      A.P.θ ≤ u := by
  let J := Nat.clog 2 (2*n)
  let K := 4+J+g
  obtain ⟨s,hs⟩ := hf.fit.calm K n
  obtain ⟨m,ht⟩ := hf.fit.choose_tail hs.pos
  obtain ⟨δ,a,k,hδ,ha,ha',hk,hk',htr⟩ := light_counts hf.fit.quota_pos hf.fit.rate_pos he K
  obtain ⟨P,hP,hg',hJ,hθ,hη,hd,hc,hpr⟩ :=
    clock_precision (lt_min hs.pos hu) he g J K a (4*R.reach*(n*M))
  let A : Kit := ⟨P,⟨K,a,m,n,k,draw,run⟩,δ,s⟩
  refine ⟨A,⟨hf,?_,?_,?_,hP,hs,(le_min_iff.mp hθ).1,(le_min_iff.mp hd).1,
    (le_min_iff.mp hη).1,ht,hc,hδ,ha,ha',hk,hk',htr,?_⟩,rfl,rfl,rfl,(le_min_iff.mp hθ).2⟩
  · simpa only [A,hg'] using hg
  · simpa only [A,hJ] using Nat.le_pow_clog (by decide : 1 < 2) (2*n)
  · simp only [A,hJ,hg',K]
  · simpa only [A,hJ] using hpr

theorem light_plan (hf : R.Fixed) (hg : R.γ = (1/2:ℝ)^g)
    (he : 0 < ε) (n : ℕ) (M : ℝ) (draw run : ℕ) :
    ∃ A : Kit, A.Fits R M ε ∧ A.b.n = n ∧ A.b.drawPrice = draw ∧ A.b.runPrice = run := by
  obtain ⟨A,h,h₁,h₂,h₃,_⟩ := fine_plan hf hg (by norm_num : (0:ℝ)<1) he n M draw run
  exact ⟨A,h,h₁,h₂,h₃⟩

end PathPrinting.Electrical
