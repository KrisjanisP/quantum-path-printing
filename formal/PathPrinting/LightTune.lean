module

public import PathPrinting.LightNoise

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Rules
open Confidence

variable {R : Rules} {K n : ℕ} {s : ℝ}

theorem Fit.quota_pos (hf : R.Fit) : 0 < R.q := by
  have ht := hf.pos
  unfold turn at ht
  linarith

/-- A single error ceiling for every possible main exponent up to K.
The internal scale search uses one more exponent than the main scale. -/
structure Calm (R : Rules) (K n : ℕ) (s : ℝ) : Prop where
  pos : 0 < s
  angle : 6*(16/R.γ)*(5*s) ≤ R.d/8
  mass : 4*s ≤ passageRate R.γ R.d
  balance : 4*(5*s) ≤ margin R.q R.γ
  edge : 6*s ≤ R.q/16
  small : 6*s < 1/24
  loop : R.load (K+1) n*s ≤ R.rate/8

theorem Fit.calm (hf : R.Fit) (K n : ℕ) : ∃ s, R.Calm K n s := by
  have hg := hf.gamma
  have hd := hf.depth.1
  have hq := hf.quota_pos
  have hp := hf.rate_pos
  have hl := hf.load_pos (K+1) n
  have hm : 0 < margin R.q R.γ := by unfold margin; positivity
  have ht : 0 < passageRate R.γ R.d := by unfold passageRate; positivity
  let s := min (R.d/8/(6*(16/R.γ)*5)) (min (passageRate R.γ R.d/4)
    (min (margin R.q R.γ/20) (min (R.q/96) (min (1/200) (R.rate/8/R.load (K+1) n)))))
  have hs : 0 < s := by unfold s; positivity
  have hb : s ≤ s := le_rfl
  conv_rhs at hb => unfold s
  simp only [le_min_iff] at hb
  obtain ⟨ha,ht',hm',hq',hu,hl'⟩ := hb
  refine ⟨s,hs,?_,by linarith only [ht'],by linarith only [hm'],by linarith only [hq'],
    by linarith only [hu],?_⟩
  · rw [← mul_assoc, mul_comm]
    exact (le_div_iff₀ (by positivity)).mp ha
  · rw [mul_comm]
    exact (le_div_iff₀ hl).mp hl'

theorem Calm.budget {V : Type} {C : Dial V} {m : ℕ} (h : R.Calm K n s) (hf : R.Fixed)
    (hk : C.K ≤ K+1) (hθ : C.P.θ ≤ s) (hd : C.drawErr ≤ s)
    (hη : C.P.η ≤ s) (ht : R.tail m ≤ s) : C.Budget R m n := by
  have hg := hf.fit.gamma
  have he : C.err ≤ 4*s := by unfold Dial.err; linarith
  have ha : C.Precise R := by
    refine ⟨hf.fit,?_,he.trans h.mass⟩
    apply le_trans _ h.angle
    gcongr
  apply Dial.budget_of_noise ha hf h.pos he hη ht
  apply le_trans _ h.loop
  have := h.pos
  unfold load
  gcongr

end PathPrinting.Electrical.Rules
