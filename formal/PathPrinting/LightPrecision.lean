module

public import PathPrinting.LightBudget

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical

theorem precision_at {θ v : ℝ} (ht : 0 < θ) (hs : θ ≤ 1/100)
    (hv : 0 < v) (g K clocks : ℕ) :
    ∃ P : Balls.Settings, Precision P ∧ P.exponent = g ∧ P.levels = K ∧
      P.clocks = clocks ∧ P.θ = θ ∧ P.η = v := by
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (16/θ) (by norm_num : (1:ℝ) < 2)
  let n := 1 + Nat.ceil (Real.log (2/v)/(2*(θ/8)^2))
  have hbits : 2/(2:ℝ)^a ≤ θ/8 := by
    have hp : 0 < (2:ℝ)^a := by positivity
    have hx := (div_lt_iff₀ ht).mp ha
    apply (div_le_iff₀ hp).2
    nlinarith
  have hlog : Real.log (2/v) ≤ 2*(n:ℝ)*(θ/8)^2 := by
    have hc := Nat.le_ceil (Real.log (2/v)/(2*(θ/8)^2))
    have hp : 0 < 2*(θ/8)^2 := by positivity
    have hx := (div_le_iff₀ hp).mp hc
    dsimp [n]
    push_cast
    nlinarith
  let P : Balls.Settings := ⟨g,K,clocks,a,n,0,θ,v,v⟩
  exact ⟨P, ⟨ht,hs,hbits,by dsimp [P,n]; omega,hv,hlog⟩,
    rfl,rfl,rfl,rfl,rfl⟩

theorem precision_exists {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (g K clocks : ℕ) :
    ∃ P : Balls.Settings, Precision P ∧ P.exponent = g ∧ P.levels = K ∧
      P.clocks = clocks ∧ P.θ ≤ u ∧ P.η ≤ v ∧
      4*Real.sqrt P.θ+P.θ/8 ≤ u := by
  let t : ℝ := min (1/10) (u/5)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : t ≤ 1/10 := min_le_left _ _
  have htu : t ≤ u/5 := min_le_right _ _
  let θ := t^2
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hsmall : θ ≤ 1/100 := by dsimp [θ]; nlinarith
  have hsqrt : Real.sqrt θ = t := by
    dsimp [θ]
    rw [Real.sqrt_sq ht.le]
  have hθt : θ ≤ t := by dsimp [θ]; nlinarith
  obtain ⟨P, hp, hg, hk, hc, hpt, hpv⟩ := precision_at hθ hsmall hv g K clocks
  refine ⟨P, hp, hg, hk, hc, ?_, hpv.le, ?_⟩
  · rw [hpt]; linarith
  · rw [hpt, hsqrt]; linarith

theorem Rules.Fit.choose_tail {R : Rules} (h : R.Fit) {t : ℝ}
    (ht : 0 < t) : ∃ m : ℕ, R.tail m ≤ t := by
  have hp : 0 < passageRate R.γ R.d := by
    have := h.gamma
    have := h.depth.1
    unfold passageRate
    positivity
  have hbase : 0 ≤ 1-passageRate R.γ R.d := by nlinarith [h.cap]
  have hlt : 1-passageRate R.γ R.d < 1 := by linarith
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one ht hlt
  refine ⟨m, ?_⟩
  unfold Rules.tail
  have hpw : 0 ≤ (1-passageRate R.γ R.d)^m := pow_nonneg hbase _
  rw [pow_succ]
  nlinarith

end PathPrinting.Electrical
