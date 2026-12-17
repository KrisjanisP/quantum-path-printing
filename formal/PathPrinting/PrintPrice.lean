module

public import PathPrinting.PrintBudget
public import PathPrinting.BudgetCap

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Scheme
open Locality Ten

theorem sufficient_bound {C : Scheme} {n : ℕ} {T : ℝ} (hn : 1024 ≤ C.N)
    (ht : 1 ≤ T) (hd : (C.depth:ℝ) ≤ C.N^2) (hc : (C.A.b.count:ℝ) ≤ C.N^6)
    (hl : C.light ≤ C.N^260*T) (ho : overhead C.P ≤ C.N^251)
    (hf : C.localFactor n ≤ C.N^60) : C.sufficient n ≤ C.N^324*T := by
  have hN : 1 ≤ C.N := by linarith
  have hN0 : 0 ≤ C.N := by linarith
  have hT : 0 ≤ T := by linarith
  have hp (a b : ℕ) (h : a ≤ b) : C.N^a ≤ C.N^b := pow_le_pow_right₀ hN h
  have hlf : 0 ≤ C.localFactor n := by unfold localFactor; positivity
  have hlo := C.light_nonneg
  have hOver := overhead_nonneg C.P
  have hcount : 0 ≤ (C.A.b.count : ℝ) := by positivity
  have hq : (overhead C.P + 8*C.A.b.count)/C.N^14 ≤ C.N^252*T := by
    have hden : 1 ≤ C.N^14 := one_le_pow₀ hN
    have hq1 : (overhead C.P + 8*C.A.b.count)/C.N^14 ≤ overhead C.P + 8*C.A.b.count := by
      exact div_le_self (by positivity) hden
    have hq2 : overhead C.P + 8*C.A.b.count ≤ 9*C.N^251 := by
      have := hp 6 251 (by omega)
      calc
        overhead C.P + 8*C.A.b.count ≤ overhead C.P + 8*C.N^6 := by gcongr
        _ ≤ 9*C.N^251 := by linarith
    have hq3 : 9*C.N^251 ≤ C.N^252*T := by
      have hx : 9 ≤ C.N*T := by nlinarith
      have hh := mul_le_mul_of_nonneg_right hx (show 0 ≤ C.N^251 by positivity)
      calc
        9*C.N^251 ≤ (C.N*T)*C.N^251 := hh
        _ = C.N^252*T := by rw [show (252:ℕ) = 251+1 by rfl, pow_add]; ring
    exact hq1.trans (hq2.trans hq3)
  have hlight : C.light*C.localFactor n ≤ C.N^320*T := by
    calc
      C.light*C.localFactor n ≤ (C.N^260*T)*C.N^60 := mul_le_mul hl hf hlf (by positivity)
      _ = C.N^320*T := by rw [show (320:ℕ) = 260+60 by rfl, pow_add]; ring
  unfold sufficient
  have hsum : C.light*C.localFactor n + (overhead C.P+8*C.A.b.count)/C.N^14 ≤ 2*(C.N^320*T) := by
    have h := mul_le_mul_of_nonneg_right (hp 252 320 (by omega)) hT
    linarith
  have hprod := mul_le_mul hd hsum (by positivity) (show 0 ≤ C.N^2 by positivity)
  have hp1 : 1 ≤ C.N^322*T := by
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN) ht
  have hpow : C.N^322*T ≤ C.N^323*T := mul_le_mul_of_nonneg_right (hp 322 323 (by omega)) hT
  have hn' : 5 ≤ C.N := by linarith
  have hh := mul_le_mul_of_nonneg_right hn' (show 0 ≤ C.N^323*T by positivity)
  have heq : C.N^2*(2*(C.N^320*T)) = 2*(C.N^322*T) := by
    rw [show (322:ℕ) = 2+320 by rfl, pow_add]; ring
  have heq2 : C.N*(C.N^323*T) = C.N^324*T := by
    rw [show (324:ℕ) = 323+1 by rfl, pow_add]; ring
  rw [heq] at hprod
  rw [heq2] at hh
  linarith

theorem coefficient_of_bound {C : Scheme} {n : ℕ} {T : ℝ} (hn : 1024 ≤ C.N)
    (ht : 1 ≤ T) (hd : (C.depth:ℝ) ≤ C.N^2) (hc : (C.A.b.count:ℝ) ≤ C.N^6)
    (hl : C.light ≤ C.N^260*T) (ho : overhead C.P ≤ C.N^251)
    (hB : 0 ≤ C.B) (hbudget : C.B ≤ C.N^324*T)
    (hg : Real.sqrt (16*C.R.reach*overlap n C.R.reach (C.A.P.θ/16) C.R.γ) ≤ C.N^60)
    (hm : C.multiplier (1/256) ≤ C.N^460) : C.coefficient (1/256) n ≤ C.N^800*T := by
  have hN : 1 ≤ C.N := by linarith
  have hN0 : 0 ≤ C.N := by linarith
  have hT : 0 ≤ T := by linarith
  have hp (a b : ℕ) (h : a ≤ b) : C.N^a ≤ C.N^b := pow_le_pow_right₀ hN h
  have hlo := C.light_nonneg
  have hh0 : 0 ≤ C.heavy := by
    unfold heavy
    exact C.A.nested_nonneg C.P hB
  have hlarge : 1 ≤ C.N^324*T := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN) ht
  have hp325 : C.N^324*T ≤ C.N^325*T :=
    mul_le_mul_of_nonneg_right (hp 324 325 (by omega)) hT
  have hfactor : (C.B+4)+(C.B+4) ≤ 3*(C.N^325*T) := by
    have hx : 10 ≤ C.N := by linarith
    have hy := mul_le_mul_of_nonneg_right hx (show 0 ≤ C.N^324*T by positivity)
    have he : C.N*(C.N^324*T) = C.N^325*T := by
      rw [show (325:ℕ) = 324+1 by rfl, pow_add]; ring
    rw [he] at hy
    linarith
  have hheavy : C.heavy ≤ C.N^332*T := by
    unfold heavy Kit.nested
    have hh : (C.A.b.count:ℝ)*((C.B+4)+(C.B+4)) ≤ C.N^6*(3*(C.N^325*T)) := by
      gcongr
    have he : C.N^6*(3*(C.N^325*T)) = 3*(C.N^331*T) := by
      rw [show (331:ℕ) = 6+325 by rfl, pow_add]; ring
    rw [he] at hh
    have hov : overhead C.P ≤ C.N^331*T := by
      have h := mul_le_mul_of_nonneg_right (hp 251 331 (by omega)) hT
      have hh' : C.N^251 ≤ C.N^251*T := by nlinarith [show 0 ≤ C.N^251 by positivity]
      linarith
    have hx : 4 ≤ C.N := by linarith
    have hy := mul_le_mul_of_nonneg_right hx (show 0 ≤ C.N^331*T by positivity)
    have he' : C.N*(C.N^331*T) = C.N^332*T := by
      rw [show (332:ℕ) = 331+1 by rfl, pow_add]; ring
    rw [he'] at hy
    linarith
  have hpart : C.heavy*C.multiplier (1/256) ≤ C.N^792*T := by
    calc
      C.heavy*C.multiplier (1/256) ≤ (C.N^332*T)*C.N^460 :=
        mul_le_mul hheavy hm (by unfold multiplier; positivity) (by positivity)
      _ = C.N^792*T := by rw [show (792:ℕ) = 332+460 by rfl, pow_add]; ring
  have hpart' : C.light*Real.sqrt (16*C.R.reach*overlap n C.R.reach (C.A.P.θ/16) C.R.γ) ≤ C.N^320*T := by
    calc
      _ ≤ (C.N^260*T)*C.N^60 := mul_le_mul hl hg (Real.sqrt_nonneg _) (by positivity)
      _ = C.N^320*T := by rw [show (320:ℕ) = 260+60 by rfl, pow_add]; ring
  unfold coefficient
  have hsum : C.light*Real.sqrt (16*C.R.reach*overlap n C.R.reach (C.A.P.θ/16) C.R.γ) + C.heavy*C.multiplier (1/256) ≤ C.N^798*T := by
    have h := mul_le_mul_of_nonneg_right (hp 320 792 (by omega)) hT
    have h' := mul_le_mul_of_nonneg_right (hp 793 798 (by omega)) hT
    have hx : 2 ≤ C.N := by linarith
    have hy := mul_le_mul_of_nonneg_right hx (show 0 ≤ C.N^792*T by positivity)
    have he : C.N*(C.N^792*T) = C.N^793*T := by
      rw [show (793:ℕ) = 792+1 by rfl, pow_add]; ring
    rw [he] at hy
    linarith
  have hterm : 0 ≤ C.light*Real.sqrt (16*C.R.reach*overlap n C.R.reach (C.A.P.θ/16) C.R.γ) + C.heavy*C.multiplier (1/256) := by
    unfold multiplier
    positivity
  have hc' := mul_le_mul hd hsum hterm (show 0 ≤ C.N^2 by positivity)
  have he : C.N^2*(C.N^798*T) = C.N^800*T := by
    rw [show (800:ℕ) = 2+798 by rfl, pow_add]; ring
  exact hc'.trans_eq he

theorem coefficient_bound {C : Scheme} {n : ℕ} {T : ℝ} (hn : 1024 ≤ C.N)
    (ht : 1 ≤ T) (hd : (C.depth:ℝ) ≤ C.N^2) (hc : (C.A.b.count:ℝ) ≤ C.N^6)
    (hl : C.light ≤ C.N^260*T) (ho : overhead C.P ≤ C.N^251)
    (hb : C.B = C.sufficient n) (hf : C.localFactor n ≤ C.N^60)
    (hg : Real.sqrt (16*C.R.reach*overlap n C.R.reach (C.A.P.θ/16) C.R.γ) ≤ C.N^60)
    (hm : C.multiplier (1/256) ≤ C.N^460) : C.coefficient (1/256) n ≤ C.N^800*T := by
  have hN : 1 ≤ C.N := by linarith
  have hB : 0 ≤ C.B := by rw [hb]; exact (C.sufficient_pos n hN).le
  have hbudget : C.B ≤ C.N^324*T := by
    rw [hb]
    exact sufficient_bound hn ht hd hc hl ho hf
  exact coefficient_of_bound hn ht hd hc hl ho hB hbudget hg hm
end PathPrinting.Electrical.Scheme
