module

public import PathPrinting.PortalPublic
public import PathPrinting.MaskTotal

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open Electrical Balls Inspection Thin.Grid

def denom (n w b : ℕ) := 12800*(w+1)^2*(grid n w 1 b).factor
def lamps (n w b : ℕ) := 512*denom n w b

/-- Precision chosen before any graph, interval, or probe outcome. -/
def settings (n w b K : ℕ) : Settings :=
  let θ : ℝ := 1/(denom n w b:ℝ)
  let η : ℝ := 1/((2:ℝ)^(20*bits b) *
    (1+Sheet.samples w (bits b) n K+(grid n w 1 b).calls+((K:ℝ)+1)*2))
  { exponent := 0
    levels := 0
    clocks := K
    bits := Nat.clog 2 (16*denom n w b)
    shots := 1+⌈Real.log (2/η)/(2*(θ/8)^2)⌉₊
    draws := 0
    θ := θ
    η := η
    δ := η }

theorem settings_clocks (n w b K : ℕ) : (settings n w b K).clocks = K := rfl

theorem settings_theta (n w b K : ℕ) :
    (settings n w b K).θ = 1/(denom n w b:ℝ) := rfl

private theorem denom_ge (n w b : ℕ) : 12800 ≤ denom n w b := by
  have hf : 0 < (grid n w 1 b).factor := by unfold factor Thin.up; positivity
  calc
    12800 = 12800*(1:ℕ)^2*1 := by norm_num
    _ ≤ denom n w b :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        (Nat.succ_le_of_lt hf)

private theorem risk_le {h : ℕ} {x S : ℝ} (hS : 0 < S) (hx : x ≤ S) :
    x*(1/((2:ℝ)^(20*h)*S)) ≤ 1/(2:ℝ)^(20*h) := by
  calc
    _ ≤ S*(1/((2:ℝ)^(20*h)*S)) := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = _ := by field_simp

private theorem clog_bound (d : ℕ) : 16*(d:ℝ) ≤ (2:ℝ)^Nat.clog 2 (16*d) := by
  have hb : 16*d ≤ 2^Nat.clog 2 (16*d) := Nat.le_pow_clog (by decide) _
  have hc : ((16*d:ℕ):ℝ) ≤ ((2^Nat.clog 2 (16*d):ℕ):ℝ) := Nat.cast_le.mpr hb
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hc

theorem settings_ok (n w b K : ℕ) :
    let P := settings n w b K
    Precision P ∧ 5*P.θ < 1/24 ∧
      12800*((w:ℝ)+1)^2*(grid n w 1 b).factor*P.θ ≤ 1 ∧
      (grid n w 1 b).calls*P.η ≤ 1/(2:ℝ)^(20*bits b) ∧
      (Sheet.publicSheet w 1 b).Limits n (lamps n w b) P ∧
      P.batchRisk ≤ 1/(2:ℝ)^(bits b) := by
  intro P
  let D : ℝ := denom n w b
  have hD : (12800:ℝ) ≤ D := by
    change ((12800:ℕ):ℝ) ≤ (denom n w b:ℝ)
    exact Nat.cast_le.mpr (denom_ge n w b)
  have hD0 : 0 < D := by linarith
  have hθ : P.θ = 1/D := rfl
  have hθ0 : 0 < P.θ := by rw [hθ]; positivity
  let s : ℝ := Sheet.samples w (bits b) n K
  let c : ℝ := (grid n w 1 b).calls
  let k : ℝ := ((K:ℝ)+1)*2
  let S := 1+s+c+k
  have hs0 : 0 ≤ s := by dsimp only [s]; positivity
  have hc0 : 0 ≤ c := by dsimp only [c]; positivity
  have hk0 : 0 ≤ k := by dsimp only [k]; positivity
  have hS : 0 < S := by dsimp only [S]; linarith
  have hη : P.η = 1/((2:ℝ)^(20*bits b)*S) := rfl
  have hη0 : 0 < P.η := by rw [hη]; positivity
  refine ⟨⟨hθ0,?_,?_,?_,hη0,?_⟩,?_,?_,?_,⟨?_,?_⟩,?_⟩
  · rw [hθ]
    exact (div_le_iff₀ hD0).2 (by linarith)
  · have hb : 16*D ≤ (2:ℝ)^P.bits := by
      have hbits : P.bits = Nat.clog 2 (16*denom n w b) := by simp only [P, settings]
      rw [hbits]
      exact clog_bound (denom n w b)
    rw [hθ]
    calc
      _ ≤ 2/(16*D) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hb
      _ = _ := by field_simp; norm_num
  · change 0 < 1+⌈Real.log (2/P.η)/(2*(P.θ/8)^2)⌉₊
    omega
  · let Q := 2*(P.θ/8)^2
    have hQ : 0 < Q := by dsimp only [Q]; positivity
    have hceil : Real.log (2/P.η)/Q ≤ (P.shots:ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))
    calc
      Real.log (2/P.η) = (Real.log (2/P.η)/Q)*Q := (div_mul_cancel₀ _ hQ.ne').symm
      _ ≤ (P.shots:ℝ)*Q := mul_le_mul_of_nonneg_right hceil hQ.le
      _ = _ := by dsimp only [Q]; ring
  · rw [hθ, mul_one_div]
    exact (div_lt_iff₀ hD0).2 (by linarith)
  · have he : D = 12800*((w:ℝ)+1)^2*(grid n w 1 b).factor := by
      simp only [D, denom, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    rw [← he, hθ, mul_one_div, div_self hD0.ne']
  · change c*P.η ≤ _
    rw [hη]
    exact risk_le hS (by dsimp only [S]; linarith)
  · rw [lamps, Nat.cast_mul, hθ]
    change (512:ℝ) ≤ 512*D*(1/D)
    rw [mul_assoc, mul_one_div, div_self hD0.ne', mul_one]
  · change s*P.η ≤ 1/(2:ℝ)^(20*bits b)
    rw [hη]
    exact risk_le hS (by dsimp only [S]; linarith)
  · have hcard : Fintype.card (Schedule.Index K) = (K+1)*2 := by simp [Schedule.Index]
    have hbatch : P.batchRisk = k*P.η := by
      change (Fintype.card (Schedule.Index K):ℝ)*P.η = k*P.η
      simp only [hcard, k, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    rw [hbatch, hη]
    apply (risk_le hS (by dsimp only [S]; linarith : k ≤ S)).trans
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega))

end PathPrinting.Blocks.Outer
