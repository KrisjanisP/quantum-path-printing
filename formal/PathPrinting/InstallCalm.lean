module

public import PathPrinting.InstallDepth
public import PathPrinting.InstallNoise
public import PathPrinting.InstallRisk
public import PathPrinting.InstallAngle

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Ten

def mainK (n g : ℕ) := 4 + Nat.clog 2 (2*n) + g

/-- Numerical conditions on the public size, with a single noise
ceiling for all possible decisions. No graph or measured index occurs. -/
structure Window (R : Rules) (g n L : ℕ) : Prop where
  large : (1024:ℝ) ≤ L
  size : n ≤ 2^L
  levels : (Nat.clog 2 (2*n):ℝ) ≤ L
  ceiling : (mainK n g:ℝ) ≤ 2*L
  length : (Prefix.levels R n:ℝ) ≤ (L:ℝ)^2
  reach : R.reach ≤ L
  scale : 4096/R.γ ≤ L
  tail : 1/passageRate R.γ R.d ≤ L
  count : 1/R.q ≤ L
  batch : 1000/(2*(R.q/16)^2) ≤ L
  repeats : 1/(4*R.rate) ≤ L
  tests : 1000/(2*((4*R.rate)/16)^2) ≤ L
  calm : R.Calm (mainK n g) n (1/(L:ℝ)^10)

variable {R : Rules} {g n L : ℕ}

theorem eventual_window (h : R.Fit) (g : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, Window R g n (size n) := by
  obtain ⟨s,hs⟩ := h.calm 0 0
  let Z := max 1024 (max (4+(g:ℝ)) (max (2/margin R.q R.γ)
    (max R.reach (max (4096/R.γ) (max (1/passageRate R.γ R.d)
    (max (1/R.q) (max (1000/(2*(R.q/16)^2)) (max (1/(4*R.rate))
    (max (1000/(2*((4*R.rate)/16)^2)) (max (1/s)
    (max (chargeBase R.γ (fractionFloor R.q) 4 1) (max R.extra (8/R.rate)))))))))))))
  obtain ⟨n₀,h₀⟩ := eventually_large Z
  refine ⟨n₀,?_⟩
  intro n hn
  obtain ⟨hp,hZ⟩ := h₀ n hn
  simp only [Z,max_le_iff] at hZ
  obtain ⟨hl,hg,hm,hu,hγ,ht,hq,hb,hr,htest,hsmall,hbase,hex,hrate⟩ := hZ
  obtain ⟨hc,hc',_,_⟩ := logs hp
  have hl' : (0:ℝ) < size n := by linarith
  have hj : (Nat.clog 2 (2*n):ℝ) ≤ size n := by exact_mod_cast hc'
  have hdepth : (Nat.clog 2 (n+1):ℝ) ≤ size n := by exact_mod_cast hc.trans hc'
  have hk : (mainK n g:ℝ) ≤ 2*size n := by unfold mainK; push_cast; linarith
  have hρ : 0 < margin R.q R.γ := by
    have := h.quota_pos
    have := h.gamma
    unfold margin
    positivity
  have hpow : n ≤ 2^size n :=
    (show n ≤ 2*n by omega).trans ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) hc'))
  refine ⟨hl,hpow,hj,hk,level_count (by linarith) hdepth hρ hm,hu,hγ,ht,hq,hb,hr,htest,?_⟩
  have h10 : (size n:ℝ) ≤ (size n:ℝ)^10 := by
    simpa using pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ size n) (by decide : 1 ≤ 10)
  have hss : 1/(size n:ℝ)^10 ≤ s := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ hs.pos).mp (hsmall.trans h10)
  refine ⟨by positivity,?_,by linarith only [hss,hs.mass],by linarith only [hss,hs.balance],
    by linarith only [hss,hs.edge],by linarith only [hss,hs.small],
    h.noise_load (by linarith) hk hdepth hbase hex hrate⟩
  apply le_trans _ hs.angle
  have := h.gamma
  gcongr

end PathPrinting.Electrical.Ten
