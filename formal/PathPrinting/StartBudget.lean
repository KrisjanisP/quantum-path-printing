module

public import PathPrinting.RootTest

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Terminal

open SimpleGraph Slots Schedule

def terminalCost {K J k : ℕ} (n m : ℕ)
    (e : Scales K → Index J → ℝ) (t : Fin k → Index J → ℝ) : ℕ :=
  cost n e + ∑ i, powers m (t i)

theorem terminal_cap {K M k n m : ℕ} (hk : 0 < K) (hm : 0 < M)
    (e : Scales K → Index (clockCap K M) → ℝ)
    (t : Fin k → Index (clockCap K M) → ℝ) :
    (terminalCost n m e t : ℝ) ≤
      (((scaleCap K+1:ℕ):ℝ)*n + (k:ℝ)*m) * 9216 * Real.sqrt ((K:ℝ)*M) := by
  have hp (i : Fin k) : (powers m (t i) : ℝ) ≤
      (m:ℝ)*9216*Real.sqrt ((K:ℝ)*M) := by
    have h := (Nat.cast_le (α := ℝ)).2 (powers_cap m (t i))
    simp only [Nat.cast_mul, Nat.cast_ofNat] at h
    have ht := (caps K M hk hm).2.2.2
    nlinarith [mul_nonneg (show (0:ℝ) ≤ m by positivity) (sub_nonneg.mpr ht)]
  have hs := scale_cap hk hm n e
  have hsum : (∑ i : Fin k, (powers m (t i) : ℝ)) ≤
      (k:ℝ)*((m:ℝ)*9216*Real.sqrt ((K:ℝ)*M)) := by
    calc
      _ ≤ ∑ _i : Fin k, (m:ℝ)*9216*Real.sqrt ((K:ℝ)*M) :=
        Finset.sum_le_sum (fun i _ => hp i)
      _ = _ := by simp
  simp only [terminalCost, Nat.cast_add, Nat.cast_sum]
  have : (0:ℝ) ≤ ((scaleCap K+1:ℕ):ℝ)*n*Real.sqrt ((K:ℝ)*M) := by positivity
  push_cast at hs ⊢
  nlinarith

theorem terminal_good {V : Type} [Fintype V] {G : SimpleGraph V}
    {Q : CutPlan G} {K J k n m : ℕ} (c : V → ℕ) (σ : Fin k → Q.Seeds)
    (e : Scales K → Index J → ℝ) (t : Fin k → Index J → ℝ)
    (he : Scaled K Q.route.length (volume G Q.source c) n e)
    (ht : Tested Q σ c (choose e) m t) :
    (terminalCost n m e t : ℝ) ≤
      (((scaleCap K+1:ℕ):ℝ)*n + (k:ℝ)*m) * 6912 *
        Real.sqrt ((Q.route.length:ℝ)*volume G Q.source c) := by
  have hchoose : (choose e : ℝ) ≤ 8*(Q.route.length:ℝ) := by
    exact_mod_cast he.2.2.2.2.1
  have hvol : (0:ℝ) ≤ volume G Q.source c := by positivity
  have hsqrt : Real.sqrt ((choose e:ℝ)*volume G Q.source c) ≤
      3 * Real.sqrt ((Q.route.length:ℝ)*volume G Q.source c) := by
    have ha := Real.sq_sqrt (show (0:ℝ) ≤ (choose e:ℝ)*volume G Q.source c by positivity)
    have hb := Real.sq_sqrt (show (0:ℝ) ≤ (Q.route.length:ℝ)*volume G Q.source c by positivity)
    have hc := mul_nonneg (sub_nonneg.mpr hchoose) hvol
    nlinarith [Real.sqrt_nonneg ((choose e:ℝ)*volume G Q.source c),
      Real.sqrt_nonneg ((Q.route.length:ℝ)*volume G Q.source c)]
  have hsqrt4 : Real.sqrt (4*(Q.route.length:ℝ)*volume G Q.source c) =
      2 * Real.sqrt ((Q.route.length:ℝ)*volume G Q.source c) := by
    rw [show (4:ℝ)*(Q.route.length:ℝ)*volume G Q.source c =
      4*((Q.route.length:ℝ)*volume G Q.source c) by ring, Real.sqrt_mul (by positivity)]
    rw [show Real.sqrt (4:ℝ) = 2 by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq_eq_abs]
      norm_num]
  have hscale := he.2.2.2.2.2.2
  rw [hsqrt4] at hscale
  have hp (i : Fin k) : (powers m (t i) : ℝ) ≤
      (m:ℝ)*6912*Real.sqrt ((Q.route.length:ℝ)*volume G Q.source c) := by
    have h := (ht i).2.2
    nlinarith [mul_nonneg (show (0:ℝ) ≤ (m:ℝ)*2304 by positivity) (sub_nonneg.mpr hsqrt)]
  have hsum : (∑ i : Fin k, (powers m (t i) : ℝ)) ≤
      (k:ℝ)*((m:ℝ)*6912*Real.sqrt ((Q.route.length:ℝ)*volume G Q.source c)) := by
    calc
      _ ≤ ∑ _i : Fin k, (m:ℝ)*6912*Real.sqrt ((Q.route.length:ℝ)*volume G Q.source c) :=
        Finset.sum_le_sum (fun i _ => hp i)
      _ = _ := by simp
  simp only [terminalCost, Nat.cast_add, Nat.cast_sum]
  have : (0:ℝ) ≤ ((scaleCap K+1:ℕ):ℝ)*n*
      Real.sqrt ((Q.route.length:ℝ)*volume G Q.source c) := by positivity
  push_cast at hscale ⊢
  nlinarith

end PathPrinting.Forest.Terminal
