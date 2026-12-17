module

public import PathPrinting.OuterRates

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open Thin.Grid Inspection Balls

theorem readings {n w b : ℕ} (hd : FitsPow (base w b) (denom n w b) 32)
    (hs : Sheet.samples w (bits b) n (1024*bits b) ≤ 2^(256*bits b))
    (hc : (grid n w 1 b).calls ≤ 2^(240*bits b)) :
    let P := settings n w b (1024*bits b)
    FitsPow (base w b) P.bits 34 ∧ FitsPow (base w b) P.shots 72 := by
  intro P
  let h := bits b
  let X := base w b
  let K := 1024*h
  change FitsPow X (denom n w b) 32 at hd
  have hh : 40 ≤ h := by change 40 ≤ 2*b+40; omega
  have hX' : 1048576 ≤ X := (base_bounds w b).1
  have hX : 2 ≤ X := by omega
  constructor
  · have hbits : P.bits = Nat.clog 2 (16*denom n w b) := by simp only [P, settings]
    rw [hbits]
    have h16 : FitsPow X 16 1 := FitsPow.one (by omega)
    have hprod := FitsPow.mul h16 hd
    have hclog : FitsPow X (Nat.clog 2 (16*denom n w b)) 33 :=
      Nat.clog_le_of_le_pow (Nat.le_trans
        (show 16*denom n w b ≤ X^33 from hprod) (Nat.lt_two_pow_self (n := X^33)).le)
    exact hclog.pad hX (by decide)
  let D : ℝ := denom n w b
  have hD : 0 < D := by
    change 0 < (denom n w b : ℝ)
    unfold denom factor Thin.up
    positivity
  let s : ℝ := Sheet.samples w h n K
  let c : ℝ := (grid n w 1 b).calls
  let k : ℝ := ((K:ℝ)+1)*2
  let S := 1+s+c+k
  have hs' : s ≤ (2:ℝ)^(256*h) := by
    change (Sheet.samples w h n K : ℝ) ≤ (2:ℝ)^(256*h)
    exact_mod_cast hs
  have hc' : c ≤ (2:ℝ)^(240*h) := by
    change ((grid n w 1 b).calls : ℝ) ≤ (2:ℝ)^(240*h)
    exact_mod_cast hc
  have hkNat : (K+1)*2 ≤ 2^(256*h) := by
    calc
      (K+1)*2 ≤ 4096*h := by change (1024*h+1)*2 ≤ 4096*h; omega
      _ ≤ 4096*2^h := Nat.mul_le_mul_left 4096 (Nat.lt_two_pow_self (n := h)).le
      _ = 2^12*2^h := by rw [show (2:ℕ)^12 = 4096 by decide]
      _ = 2^(12+h) := (pow_add _ _ _).symm
      _ ≤ 2^(256*h) := Nat.pow_le_pow_right (by decide) (by omega)
  have hk : k ≤ (2:ℝ)^(256*h) := by
    change ((K:ℝ)+1)*2 ≤ (2:ℝ)^(256*h)
    exact_mod_cast hkNat
  have hS1 : 1 ≤ S := by
    have hs0 : 0 ≤ s := by dsimp only [s]; positivity
    have hc0 : 0 ≤ c := by dsimp only [c]; positivity
    have hk0 : 0 ≤ k := by dsimp only [k]; positivity
    dsimp only [S]
    linarith
  have hpow (i : ℕ) : (1:ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
  have hpow_le {i j : ℕ} (hij : i ≤ j) : (2:ℝ)^i ≤ 2^j :=
    pow_le_pow_right₀ (by norm_num) hij
  have hS : S ≤ (2:ℝ)^(260*h) := by
    have hcc := hc'.trans (hpow_le (show 240*h ≤ 256*h by omega))
    calc
      S ≤ 4*(2:ℝ)^(256*h) := by dsimp only [S]; linarith [hpow (256*h)]
      _ = (2:ℝ)^(2+256*h) := by rw [pow_add]; norm_num
      _ ≤ (2:ℝ)^(260*h) := hpow_le (by omega)
  have hinv : 2/P.η = 2*((2:ℝ)^(20*h)*S) := by
    change 2/(1/((2:ℝ)^(20*h)*S)) = _
    rw [one_div, div_inv_eq_mul]
  have hinv1 : 1 ≤ 2/P.η := by
    rw [hinv]
    exact one_le_mul_of_one_le_of_one_le (by norm_num)
      (one_le_mul_of_one_le_of_one_le (hpow _) hS1)
  have hinv_le : 2/P.η ≤ (2:ℝ)^(300*h) := by
    rw [hinv]
    calc
      _ ≤ 2*((2:ℝ)^(20*h)*(2:ℝ)^(260*h)) := by gcongr
      _ = (2:ℝ)^(1+20*h+260*h) := by rw [pow_add, pow_add, pow_one, mul_assoc]
      _ ≤ _ := hpow_le (by omega)
  have hlog := Real.log_le_log (zero_lt_one.trans_le hinv1) hinv_le
  rw [Real.log_pow] at hlog
  have hlog2 : Real.log 2 ≤ 1 := by
    have hh₂ := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  have hlog_le : Real.log (2/P.η) ≤ 300*(h:ℝ) := by
    push_cast at hlog
    exact hlog.trans ((mul_le_mul_of_nonneg_left hlog2 (by positivity)).trans (mul_one _).le)
  have hscale : 1048576*h ≤ X := Nat.mul_le_mul_right h
    (Nat.le_mul_of_pos_right _ (show 0 < w+1 by omega))
  have hscaleR : 1048576*(h:ℝ) ≤ (X:ℝ) := by exact_mod_cast hscale
  have hlog32 : RatePow (X:ℝ) (Real.log (2/P.η)*32) 1 :=
    RatePow.one (mul_nonneg (Real.log_nonneg hinv1) (by norm_num)) (by
      have hh0 : 0 ≤ (h:ℝ) := by positivity
      linarith)
  have hdenom : RatePow (X:ℝ) (D^2) 64 := by
    simpa only [Nat.cast_pow] using (hd.pow 2).cast
  have hθ : P.θ = 1/D := rfl
  have hquot : Real.log (2/P.η)/(2*(P.θ/8)^2) = Real.log (2/P.η)*32*D^2 := by
    rw [hθ]
    generalize Real.log (2/P.η) = L
    field_simp [hD.ne']
    ring
  have hquot_le : Real.log (2/P.η)/(2*(P.θ/8)^2) ≤ (X:ℝ)^67 := by
    rw [hquot]
    have hR : 2 ≤ (X:ℝ) := by exact_mod_cast hX
    exact ((hlog32.mul hdenom).pad hR (show 1+64 ≤ 67 by decide)).2
  have hceil : FitsPow X ⌈Real.log (2/P.η)/(2*(P.θ/8)^2)⌉₊ 67 :=
    Nat.ceil_le.mpr (by simpa only [Nat.cast_pow] using hquot_le)
  have hone : FitsPow X 1 0 := by simp [FitsPow]
  have hshots : P.shots = 1+⌈Real.log (2/P.η)/(2*(P.θ/8)^2)⌉₊ := by
    simp only [P, settings]
  rw [hshots]
  exact (hone.add hceil hX).pad hX (by decide)

end PathPrinting.Blocks.Outer
