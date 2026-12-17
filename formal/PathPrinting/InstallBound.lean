module

public import PathPrinting.BudgetGlobal

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Scheme
open Locality Ten

private theorem core {C : Scheme} (hn : 1024 ≤ C.N)
    (hu : C.R.reach ≤ C.N) (hg : 0 < C.R.γ) :
    2602*C.R.reach/(((1/256:ℝ)/16)*C.R.γ^2) ≤ C.N^5 := by
  have hN : 1 ≤ C.N := by linarith
  have hγ : 0 < C.R.γ^2 := sq_pos_of_pos hg
  have hU : 0 ≤ C.R.reach := by
    unfold Rules.reach
    positivity
  have hi : 1 / C.R.γ^2 ≤ C.R.reach := by
    unfold Rules.reach
    apply div_le_div_of_nonneg_right _ (le_of_lt hγ)
    norm_num
  have hm : C.R.reach * (1 / C.R.γ^2) ≤ C.N^2 := by
    calc
      _ ≤ C.N*C.N := mul_le_mul hu (hi.trans hu) (by positivity) (by linarith)
      _ = _ := by ring
  have hc : (2602*4096:ℝ) ≤ C.N^3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1024) hn 3
    norm_num at h ⊢
    linarith
  have hp : (2602*4096:ℝ)*C.N^2 ≤ C.N^5 := by
    calc
      _ ≤ C.N^3*C.N^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ = _ := by ring
  calc
    _ = (2602*4096)*(C.R.reach*(1/C.R.γ^2)) := by ring
    _ ≤ (2602*4096)*C.N^2 := mul_le_mul_of_nonneg_left hm (by norm_num)
    _ ≤ _ := hp

private theorem overlap_bound {C : Scheme} {n : ℕ} (hn : 1024 ≤ C.N)
    (hu : C.R.reach ≤ C.N) (hg : 0 < C.R.γ)
    (hl : (Nat.log 2 n:ℝ)+1 ≤ C.N)
    (ht : C.A.P.θ = theta C.N (1/256) 1) :
    overlap n C.R.reach (C.A.P.θ/16) C.R.γ ≤ C.N^86 := by
  have hN : 1 ≤ C.N := by linarith
  have hNp : 0 < C.N := by linarith
  have hlog : 0 ≤ (Nat.log 2 n:ℝ)+1 := by positivity
  have hb := core hn hu hg
  have hU : 0 ≤ C.R.reach := by unfold Rules.reach; positivity
  have he : overlap n C.R.reach (C.A.P.θ/16) C.R.γ =
      ((Nat.log 2 n:ℝ)+1) * (2602*C.R.reach/(((1/256:ℝ)/16)*C.R.γ^2)) * C.N^80 := by
    rw [ht]
    simp only [overlap, theta, Fin.val_one]
    norm_num
    field_simp; ring
  rw [he]
  calc
    _ ≤ C.N * C.N^5 * C.N^80 := by
      gcongr
    _ = _ := by ring

theorem factor_bounds {C : Scheme} {n : ℕ} (hn : 1024 ≤ C.N)
    (hu : C.R.reach ≤ C.N) (hg : 0 < C.R.γ)
    (hl : (Nat.log 2 n:ℝ)+1 ≤ C.N)
    (ht : C.A.P.θ = theta C.N (1/256) 1) :
    C.localFactor n ≤ C.N^60 ∧
    Real.sqrt (16*C.R.reach*overlap n C.R.reach (C.A.P.θ/16) C.R.γ) ≤ C.N^60 ∧
    C.multiplier (1/256) ≤ C.N^460 := by
  have hN : 1 ≤ C.N := by linarith
  have hU : 0 ≤ C.R.reach := by unfold Rules.reach; positivity
  have ho := overlap_bound hn hu hg hl ht
  have hpower : (256:ℝ)*C.N*C.N^86 ≤ (C.N^60)^2 := by
    have h := pow_le_pow_right₀ hN (show 88 ≤ 120 by norm_num)
    have he : C.N^88 = C.N*C.N^87 := by ring
    have hf : C.N^120 = (C.N^60)^2 := by ring
    rw [he, hf] at h
    have hs : (256:ℝ) ≤ C.N := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (pow_nonneg (by linarith : 0 ≤ C.N) 87)]
  have hov : 0 ≤ overlap n C.R.reach (C.A.P.θ/16) C.R.γ := by
    unfold overlap
    rw [ht]
    unfold theta
    positivity
  have hsqrt : Real.sqrt (256*C.R.reach*overlap n C.R.reach (C.A.P.θ/16) C.R.γ) ≤ C.N^60 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · exact (show 256*C.R.reach*overlap n C.R.reach (C.A.P.θ/16) C.R.γ ≤ 256*C.N*C.N^86 by gcongr).trans hpower
  have hsqrt' : Real.sqrt (16*C.R.reach*overlap n C.R.reach (C.A.P.θ/16) C.R.γ) ≤ C.N^60 := by
    apply le_trans (Real.sqrt_le_sqrt ?_) hsqrt
    nlinarith [mul_nonneg hU hov]
  have hb := core hn hu hg
  have hcore : 0 ≤ 2602*C.R.reach/(((1/256:ℝ)/16)*C.R.γ^2) := by positivity
  have hsmall : Real.sqrt (16*C.R.reach*(2602*C.R.reach/(((1/256:ℝ)/16)*C.R.γ^2))) ≤ C.N^4 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · have h16 : (16:ℝ) ≤ C.N^2 := by nlinarith [sq_nonneg (C.N-1024)]
      calc
        _ ≤ 16*C.N*C.N^5 := by gcongr
        _ ≤ C.N^2*C.N*C.N^5 := by gcongr
        _ = _ := by ring
  refine ⟨hsqrt, hsqrt', ?_⟩
  unfold multiplier
  have h10 : (10:ℝ) ≤ C.N^5 := by
    have h := pow_le_pow_right₀ hN (show 1 ≤ 5 by norm_num)
    norm_num at h
    linarith
  calc
    _ ≤ 10*C.N^4*C.N^451 := by gcongr
    _ ≤ C.N^5*C.N^4*C.N^451 := by gcongr
    _ = _ := by ring

end PathPrinting.Electrical.Scheme

