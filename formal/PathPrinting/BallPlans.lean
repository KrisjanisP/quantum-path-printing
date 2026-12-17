module

public import PathPrinting.BallPlanShape

@[expose] public section
noncomputable section
namespace PathPrinting.Balls
open Schedule

theorem margin_valid {α γ : ℝ} (ha : 0 < α) (hg : 0 < γ) :
    let θ := marginSize α γ
    0 < θ ∧ θ ≤ 1/100 ∧ Tolerance α γ (5*θ) ∧
      4*Real.sqrt θ + θ/8 ≤ γ^2/10000 := by
  intro θ
  have hp : 0 < θ := by
    dsimp [θ, marginSize, fraction]
    positivity
  have h1 : θ ≤ 1/100 := (min_le_left _ _).trans
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have h2 : θ ≤ (fraction γ/8)/5 := (min_le_left _ _).trans
    ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have h3 : θ ≤ (α*γ/10000)/5 := (min_le_left _ _).trans
    ((min_le_left _ _).trans (min_le_right _ _))
  have h4 : θ ≤ (γ^2/10000)/5 := (min_le_left _ _).trans (min_le_right _ _)
  have h5 : θ ≤ (γ^2/80000)^2 := min_le_right _ _
  have hs : Real.sqrt θ ≤ γ^2/80000 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by positivity, h5⟩
  refine ⟨hp, h1, ⟨?_, ?_, ?_⟩, ?_⟩ <;> linarith

theorem plan_exact {b A : ℕ} {α : ℝ} (ha : 0 < α) (ha' : α ≤ 1)
    (hA : 0 < A) (N : ℕ) (M δ : ℝ) (hd : 0 < δ) :
    ∃ P : Settings, P.Ready b A α ∧ threshold b A α < 2*P.γ ∧
      4*(N:ℝ) ≤ (2:ℝ)^P.levels ∧
      4*P.radius b α/P.θ * ((N:ℝ)*M) ≤ (Calibration.clock P.clocks)^2 ∧
      P.risk ≤ δ ∧ P.Planned b α N M δ := by
  obtain ⟨k, hk, hk', _⟩ := dyadic_rate ha ha' hA b
  let g : ℝ := (1/2:ℝ)^k
  have hg : 0 < g := by dsimp [g]; positivity
  let θ := marginSize α g
  obtain ⟨ht, ht1, htol, hbias⟩ := margin_valid ha hg
  let a := above (16/θ)
  have ha2 : 16/θ < (2:ℝ)^a := above_lt _
  let L := above (4*(N:ℝ))
  have hL : 4*(N:ℝ) < (2:ℝ)^L := above_lt _
  let U : ℝ := 512/g + (4*(minimumLength b α : ℝ)+7*boundaryRadius b) + 1
  let K := above (4*U/θ * ((N:ℝ)*M))
  have hK : 4*U/θ * ((N:ℝ)*M) < (2:ℝ)^K := above_lt _
  let R := trialCount g (δ/2)
  let D : ℝ := 1 + ((L:ℝ)+2)*Fintype.card (Index K)+3*R
  have hD : 0 < D := by dsimp [D]; positivity
  let η : ℝ := δ/(2*D)
  have he : 0 < η := by dsimp [η]; positivity
  let n := 1 + Nat.ceil (Real.log (2/η)/(2*(θ/8)^2))
  let P : Settings := ⟨k,L,K,a,n,R,θ,η,δ/2⟩
  have hprec : 2/(2:ℝ)^a ≤ θ/8 := by
    have hp : 0 < (2:ℝ)^a := by positivity
    have hx := (div_lt_iff₀ ht).mp ha2
    apply (div_le_iff₀ hp).2
    nlinarith
  have hlog : Real.log (2/η) ≤ 2*(n:ℝ)*(θ/8)^2 := by
    have hc := Nat.le_ceil (Real.log (2/η)/(2*(θ/8)^2))
    have hp : 0 < 2*(θ/8)^2 := by positivity
    have hx := (div_le_iff₀ hp).mp hc
    dsimp [n]
    push_cast
    nlinarith
  have hclock : 4*U/θ * ((N:ℝ)*M) ≤ (Calibration.clock K)^2 := by
    unfold Calibration.clock
    have hp : 1 ≤ (2:ℝ)^K := one_le_pow₀ (by norm_num)
    have hs : (2:ℝ)^K ≤ ((2:ℝ)^K*2)^2 := by nlinarith
    exact hK.le.trans (by simpa only [pow_succ] using hs)
  refine ⟨P, ?_, ?_, ?_, ?_, ?_, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
  · exact ⟨hk, htol, hbias, ht, ht1, hprec, by dsimp [P,n]; omega,
      he, hlog, by dsimp [P]; positivity, le_refl _⟩
  · exact hk'
  · exact hL.le
  · exact hclock
  · dsimp [P, Settings.risk, Settings.batchRisk, Settings.selectionRisk]
    dsimp [η, D]
    have hd' : 0 < 2*D := by positivity
    dsimp [D] at hd'
    have hmul := mul_le_mul_of_nonneg_right (show (0:ℝ) ≤ δ by linarith)
      (show (0:ℝ) ≤ 1 by norm_num)
    field_simp
    nlinarith

theorem plan_ready {b A : ℕ} {α : ℝ} (ha : 0 < α) (ha' : α ≤ 1)
    (hA : 0 < A) (N : ℕ) (M δ : ℝ) (hd : 0 < δ) :
    ∃ P : Settings, P.Ready b A α ∧ threshold b A α < 2*P.γ ∧
      4*(N:ℝ) ≤ (2:ℝ)^P.levels ∧
      4*P.radius b α/P.θ * ((N:ℝ)*M) ≤ (Calibration.clock P.clocks)^2 ∧
      P.risk ≤ δ := by
  obtain ⟨P,h,hγ,hl,hk,hr,_⟩ := plan_exact (b := b) ha ha' hA N M δ hd
  exact ⟨P,h,hγ,hl,hk,hr⟩

end PathPrinting.Balls
