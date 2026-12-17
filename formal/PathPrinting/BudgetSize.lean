module

public import PathPrinting.BudgetTen
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Ten

def size (n : ℕ) : ℕ := 2^Nat.clog 2 (Nat.clog 2 (2*n))

theorem size_spec {n : ℕ} (hn : 0 < n) :
    Nat.log 2 n + 1 ≤ size n ∧ size n < 2*Nat.clog 2 (2*n) := by
  have hp := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hc : Nat.log 2 n + 1 ≤ Nat.clog 2 (2*n) := by
    have : 2 ^ Nat.log 2 n < 2*n := by omega
    have := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).2 this
    omega
  have hs := Nat.le_pow_clog (by decide : 1 < 2) (Nat.clog 2 (2*n))
  unfold size
  constructor
  · omega
  · by_cases h : Nat.clog 2 (2*n) = 1
    · rw [h]; norm_num
    · have hM : 1 < Nat.clog 2 (2*n) := by omega
      have hu := Nat.pow_pred_clog_lt_self (b := 2) (by decide) hM
      have hcpos : 0 < Nat.clog 2 (Nat.clog 2 (2*n)) := Nat.clog_pos (by decide) hM
      have he := Nat.succ_pred_eq_of_pos hcpos
      rw [← he, pow_succ]
      omega

theorem eventual_room {a U γ η : ℝ} (ha : 0 < a) (ha' : a ≤ 1/100)
    (hu : 1 ≤ U) (hg : 0 < γ) (he : 0 < η) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, Room n (size n) a U γ η ∧
      1 < (size n:ℝ) ∧ 5*(1/(size n:ℝ)^32) ≤ η ∧
      256*U ≤ (size n:ℝ)^10 := by
  let C := 25600*U*(2602*U/((a/16)*γ^2))
  obtain ⟨m, hm⟩ := exists_nat_gt (max 2 (max (256*U) (max (5/η) (max (256*U/η) (C/η)))))
  have hm2 : (2:ℝ) < m := lt_of_le_of_lt (le_max_left _ _) hm
  have hmU : 256*U < m := lt_of_le_of_lt
    ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hm5 : 5/η < m := lt_of_le_of_lt
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hmE : 256*U/η < m := lt_of_le_of_lt
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))) hm
  have hmC : C/η < m := lt_of_le_of_lt
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))) hm
  refine ⟨2^m, ?_⟩
  intro n hn
  have hnpos : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hlog : m ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have hs := (size_spec hnpos).1
  have hmN : (m:ℝ) ≤ size n := by exact_mod_cast (show m ≤ size n by omega)
  have hN : (1:ℝ) ≤ size n := by linarith
  have hN2 : (1:ℝ) < size n := by linarith
  have hp (k : ℕ) (hk : 1 ≤ k) : (size n:ℝ) ≤ (size n:ℝ)^k := by
    calc
      (size n:ℝ) = (size n:ℝ)^1 := by simp
      _ ≤ _ := pow_le_pow_right₀ hN hk
  have hE : 256*U ≤ η*(size n:ℝ)^22 := by
    have := (div_lt_iff₀ he).mp hmE
    nlinarith [hp 22 (by omega)]
  have hC : C ≤ η*(size n:ℝ)^3 := by
    have := (div_lt_iff₀ he).mp hmC
    nlinarith [hp 3 (by omega)]
  have h5 : 5 ≤ η*(size n:ℝ)^32 := by
    have := (div_lt_iff₀ he).mp hm5
    nlinarith [hp 32 (by omega)]
  refine ⟨⟨hN, ?_, ha, ha', hu, hg, he, ?_, hC⟩, hN2, ?_, ?_⟩
  · exact_mod_cast hs
  · have := mul_le_mul_of_nonneg_right hE (show (0:ℝ) ≤ (size n:ℝ)^10 by positivity)
    nlinarith [show (size n:ℝ)^22 * (size n:ℝ)^10 = (size n:ℝ)^32 by ring]
  · have hpos : (0:ℝ) < (size n:ℝ)^32 := by positivity
    rw [one_div, ← div_eq_mul_inv]
    exact (div_le_iff₀ hpos).2 (by nlinarith)
  · exact (le_of_lt (lt_of_lt_of_le hmU hmN)).trans (hp 10 (by omega))

end PathPrinting.Electrical.Ten
