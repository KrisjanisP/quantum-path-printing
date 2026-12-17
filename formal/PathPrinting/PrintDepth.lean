module

public import PathPrinting.BudgetDepth

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical

def Enough (R : Rules) (d : ℕ) (b : Bool) (k : ℕ) :=
  (1-margin R.q R.γ)^((k+(if b then 0 else 1))/2)*(d:ℝ) < 1

theorem Enough.zero {R : Rules} {d : ℕ} {b : Bool} (h : Enough R d b 0) : d = 0 := by
  have hd : (d : ℝ) < 1 := by cases b <;> simpa [Enough] using h
  have : d < 1 := by exact_mod_cast hd
  omega

theorem Enough.dry {R : Rules} {d k : ℕ} (h : Enough R d true (k+1)) :
    Enough R d false k := by
  simpa [Enough] using h

theorem Enough.child {R : Rules} {d k m : ℕ} {b : Bool}
    (h : Enough R d b (k+1)) (hρ : 0 < margin R.q R.γ)
    (h1 : margin R.q R.γ ≤ 1)
    (hm : (m:ℝ) ≤ (1-margin R.q R.γ)*d) (b' : Bool) :
    Enough R m b' k := by
  have hbase : 0 ≤ 1-margin R.q R.γ := by linarith
  have hbase1 : 1-margin R.q R.γ ≤ 1 := by linarith
  have he : (k+1+(if b then 0 else 1))/2 ≤
      (k+(if b' then 0 else 1))/2+1 := by
    cases b <;> cases b' <;> simp <;> omega
  have hp := pow_le_pow_of_le_one hbase hbase1 he
  unfold Enough at h ⊢
  calc
    _ ≤ (1-margin R.q R.γ)^((k+(if b' then 0 else 1))/2) *
        ((1-margin R.q R.γ)*d) :=
          mul_le_mul_of_nonneg_left hm (pow_nonneg hbase _)
    _ = (1-margin R.q R.γ)^((k+(if b' then 0 else 1))/2+1)*d := by
          rw [pow_succ]; ring
    _ ≤ (1-margin R.q R.γ)^((k+1+(if b then 0 else 1))/2)*d :=
          mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _)
    _ < 1 := h

theorem Enough.root {R : Rules} {d n : ℕ}
    (hρ : 0 < margin R.q R.γ) (h1 : margin R.q R.γ ≤ 1)
    (hd : d ≤ n) (b : Bool) : Enough R d b (2*Prefix.levels R n) := by
  have he : (2*Prefix.levels R n+(if b then 0 else 1))/2 =
      Prefix.levels R n := by cases b <;> simp; omega
  unfold Enough
  rw [he]
  have hdec : (1-margin R.q R.γ)^(Prefix.levels R n) ≤ 1/((n:ℝ)+1) :=
    Confidence.decay hρ h1 (by positivity) (Prefix.repeats_le_levels R n hρ)
  have hd' : (d:ℝ) ≤ n := by exact_mod_cast hd
  have hlt : 1/((n:ℝ)+1) * (d:ℝ) < 1 := by
    rw [one_div, inv_mul_lt_iff₀ (by positivity)]
    linarith
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hdec (Nat.cast_nonneg _)) hlt

end PathPrinting.Electrical
