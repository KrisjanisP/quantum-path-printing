module

public import PathPrinting.BallPlans
public import PathPrinting.BallDepth

@[expose] public section
noncomputable section
namespace PathPrinting.Balls

def maxDepth (A : ℕ) (α : ℝ) (N : ℕ) :=
  depth (α^4/(4096*20000^2*(A:ℝ)^6)) N

theorem depth_le {b A : ℕ} {α γ : ℝ} (hb : 1 ≤ b) (hA : b ≤ A)
    (ha : 0 < α) (ha' : α ≤ 1) (h : threshold b A α < 2*γ) (N : ℕ) :
    depth (fraction γ) N ≤ maxDepth A α N := by
  have hAp : (0:ℝ) < A := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < b) hA)
  have hp : 0 < α^4/(4096*20000^2*(A:ℝ)^6) := by positivity
  have hf := fraction_lower hb hA ha ha' h
  have hl : 0 ≤ -Real.log (1/((N:ℝ)+1)) := by
    apply neg_nonneg.mpr
    apply Real.log_nonpos (by positivity)
    apply (div_le_one (by positivity)).2
    have hn : (0:ℝ) ≤ N := by positivity
    linarith
  unfold depth maxDepth Confidence.repeats
  apply Nat.ceil_le_ceil
  exact div_le_div_of_nonneg_left hl (by positivity) (by linarith)

def nodeBudget (A : ℕ) (α : ℝ) (N : ℕ) (δ : ℝ) :=
  δ / (1 + maxDepth A α N * (2*(N:ℝ)))

theorem plan_sized {b A : ℕ} {α : ℝ} (hb : 1 ≤ b) (hA : b ≤ A)
    (ha : 0 < α) (ha' : α ≤ 1) (N : ℕ) (M δ : ℝ) (hd : 0 < δ) :
    ∃ P : Settings, P.Ready b A α ∧ threshold b A α < 2*P.γ ∧
      4*(N:ℝ) ≤ (2:ℝ)^P.levels ∧
      4*P.radius b α/P.θ * ((N:ℝ)*M) ≤ (Calibration.clock P.clocks)^2 ∧
      (depth (fraction P.γ) N:ℝ)*(2*N*P.risk) ≤ δ ∧
      P.Planned b α N M (nodeBudget A α N δ) := by
  have hAp : 0 < A := lt_of_lt_of_le (by omega) hA
  let D : ℝ := 1 + maxDepth A α N * (2*(N:ℝ))
  have hD : 0 < D := by dsimp [D]; positivity
  obtain ⟨P, hr, ht, hl, hc, hk, hs⟩ :=
    plan_exact ha ha' hAp N M (δ/D) (by positivity)
  refine ⟨P, hr, ht, hl, hc, ?_, hs⟩
  have hn := hr.nonneg
  have hdepth : (depth (fraction P.γ) N : ℝ) ≤ maxDepth A α N := by
    exact_mod_cast depth_le hb hA ha ha' ht N
  have hmul := mul_le_mul_of_nonneg_right hdepth
    (show 0 ≤ 2*(N:ℝ)*P.risk by positivity)
  have hk' := (le_div_iff₀ hD).mp hk
  dsimp [D] at hk'
  nlinarith

theorem plan_limit {b A : ℕ} {α : ℝ} (hb : 1 ≤ b) (hA : b ≤ A)
    (ha : 0 < α) (ha' : α ≤ 1) (N : ℕ) (M δ : ℝ) (hd : 0 < δ) :
    ∃ P : Settings, P.Ready b A α ∧ threshold b A α < 2*P.γ ∧
      4*(N:ℝ) ≤ (2:ℝ)^P.levels ∧
      4*P.radius b α/P.θ * ((N:ℝ)*M) ≤ (Calibration.clock P.clocks)^2 ∧
      (depth (fraction P.γ) N:ℝ)*(2*N*P.risk) ≤ δ := by
  obtain ⟨P,h,hγ,hl,hk,hr,_⟩ := plan_sized hb hA ha ha' N M δ hd
  exact ⟨P,h,hγ,hl,hk,hr⟩

end PathPrinting.Balls
