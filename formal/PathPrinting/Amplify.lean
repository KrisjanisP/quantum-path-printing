module

public import PathPrinting.FirstCut
public import PathPrinting.QueryBudget

@[expose] public section

namespace PathPrinting.Forest.Search

open MeasureTheory
open scoped PathPrinting.GraphFlow

/-- `q` is an integer upper bound for the reciprocal error. Using
binary lengths avoids computing a ceiling of a transcendental value. -/
def trialCount (T q : ℕ) : ℕ := 1 + 2147483648 * (2 + Nat.clog 2 T + Nat.clog 2 q)

def drawCount (R q : ℕ) : ℕ := 15 * (1 + Nat.clog 2 R + Nat.clog 2 q)

@[simp] theorem trialCount_pos (T q : ℕ) : 0 < trialCount T q := by
  simp [trialCount]

noncomputable section

def trialsFor (T : ℕ) (δ : ℝ) : ℕ := trialCount T ⌈1 / δ⌉₊

def drawsFor (R : ℕ) (δ : ℝ) : ℕ := drawCount R ⌈1 / δ⌉₊

theorem trialsFor_inv (T q : ℕ) : trialsFor T (1 / (q : ℝ)) = trialCount T q := by
  simp [trialsFor, Nat.ceil_natCast]

theorem drawsFor_inv (R q : ℕ) : drawsFor R (1 / (q : ℝ)) = drawCount R q := by
  simp [drawsFor, Nat.ceil_natCast]

private theorem log_le_clogs (c T : ℕ) (ht : (0 : ℝ) < T) (δ : ℝ) (hδ : 0 < δ) :
    Real.log (2^c * (T : ℝ) / δ) ≤ (c + Nat.clog 2 T + Nat.clog 2 ⌈1 / δ⌉₊ : ℕ) := by
  have hT : (T : ℝ) ≤ (2 : ℝ)^Nat.clog 2 T := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) T
  have hq : 1 / δ ≤ (2 : ℝ)^Nat.clog 2 ⌈1 / δ⌉₊ := (Nat.le_ceil _).trans (by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ⌈1 / δ⌉₊)
  have hb : (2 : ℝ)^c * T / δ ≤ 2^(c + Nat.clog 2 T + Nat.clog 2 ⌈1 / δ⌉₊) := by
    calc
      _ = 2^c * (T : ℝ) * (1 / δ) := by rw [← mul_div_assoc, mul_one]
      _ ≤ 2^c * 2^Nat.clog 2 T * 2^Nat.clog 2 ⌈1 / δ⌉₊ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hT (by positivity)) hq
          (by positivity) (by positivity)
      _ = _ := by simp only [pow_add]
  have hl₂ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (Real.log_le_log (by positivity) hb).trans (by
    rw [Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hl₂)

theorem fit_budget (T R : ℕ) (hT : 0 < T) (hR : 0 < R) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < trialsFor T δ ∧ 0 < η ∧
      Real.log (2/η) ≤ 2*(trialsFor T δ:ℝ)*(1/65536)^2 ∧
      (T:ℝ)*η + (R:ℝ)*(93/100:ℝ)^drawsFor R δ ≤ δ := by
  have ht : (0:ℝ) < T := by exact_mod_cast hT
  have hr : (0:ℝ) < R := by exact_mod_cast hR
  let η : ℝ := δ / (2 * T)
  have hη : 0 < η := by dsimp [η]; positivity
  have hn : 0 < trialsFor T δ := by simp [trialsFor]
  have hl : Real.log (2/η) ≤ 2*(trialsFor T δ:ℝ)*(1/65536)^2 := by
    have heq : 2 / η = 4 * T / δ := by
      dsimp [η]
      field_simp
      ring
    rw [heq]
    have hc := log_le_clogs 2 T ht δ hδ
    norm_num1 at hc
    simp only [trialsFor, trialCount, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      Nat.cast_ofNat] at hc ⊢
    nlinarith only [hc]
  have hbase : (93/100:ℝ) ≤ Real.exp (-(7/100:ℝ)) := by
    have h := Real.add_one_le_exp (-(7/100:ℝ))
    linarith
  have hp : (93/100:ℝ) ^ drawsFor R δ ≤ Real.exp (-(7/100:ℝ) * drawsFor R δ) := by
    calc
      _ ≤ Real.exp (-(7/100:ℝ)) ^ drawsFor R δ := pow_le_pow_left₀ (by norm_num) hbase _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have ha := log_le_clogs 1 R hr δ hδ
  have hN := Nat.cast_nonneg (α := ℝ) (1 + Nat.clog 2 R + Nat.clog 2 ⌈1 / δ⌉₊)
  have hexp : -(7/100:ℝ) * drawsFor R δ ≤ -Real.log (2 * R / δ) := by
    norm_num1 at ha
    simp only [drawsFor, drawCount, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      Nat.cast_ofNat] at ha hN ⊢
    linarith only [ha, hN]
  have he : Real.exp (-(7/100:ℝ) * drawsFor R δ) ≤ δ / (2 * R) := by
    calc
      _ ≤ Real.exp (-Real.log (2 * R / δ)) := Real.exp_le_exp.mpr hexp
      _ = _ := by
        rw [Real.exp_neg, Real.exp_log (by positivity)]
        field_simp
  have htest : T * η = δ / 2 := by
    dsimp [η]
    field_simp
  have hrow : (R : ℝ) * (93/100:ℝ)^drawsFor R δ ≤ δ / 2 := by
    calc
      _ ≤ R * (δ / (2 * R)) := by gcongr; exact hp.trans he
      _ = _ := by field_simp
  exact ⟨η, hn, hη, hl, by rw [htest]; linarith⟩

variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)

def repeats (δ : ℝ) : ℕ := trialsFor (Fintype.card Q.Test) δ

def attempts (δ : ℝ) : ℕ := drawsFor (Fintype.card Q.Row) δ

variable [MeasurableSpace (Option G.edgeSet)] [MeasurableSingletonClass (Option G.edgeSet)]

theorem confident (hQ : Q.Valid) (δ : ℝ) (hδ : 0 < δ) :
    Q.experiment.real {u | ¬ Q.Success (Q.attempts δ)
      (Confidence.estimate (Q.repeats δ) u.1) u.2} ≤ δ := by
  classical
  let : Nonempty V := ⟨Q.root⟩
  have ht : 0 < Fintype.card Q.Test := Fintype.card_pos
  have hr : 0 < Fintype.card Q.Row := Fintype.card_pos
  obtain ⟨η, hn, hη, hl, hb⟩ := fit_budget (Fintype.card Q.Test) (Fintype.card Q.Row) ht hr δ hδ
  exact (Q.failure_le hQ (Q.repeats δ) (Q.attempts δ) η hn hη hl).trans hb

end
end PathPrinting.Forest.Search
