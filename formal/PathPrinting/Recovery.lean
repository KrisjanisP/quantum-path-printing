module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset

namespace PathPrinting.Recovery

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

def charge (p : ι → Option ι) (c : ι → ℝ) (i : ι) : ℝ :=
  ((p i).map c).getD 0

omit [Fintype ι] [DecidableEq ι] in
lemma charge_nonneg (p : ι → Option ι) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) :
    ∀ i, 0 ≤ charge p c i := by
  intro i
  simp only [charge]
  cases p i <;> simp [hc]

lemma sum_charge_le (p : ι → Option ι) (c : ι → ℝ) (B : ℝ)
    (hc : ∀ i, 0 ≤ c i)
    (hB : ∀ v, ((univ.filter fun i => p i = some v).card : ℝ) ≤ B) :
    ∑ i, charge p c i ≤ B * ∑ i, c i := by
  classical
  calc
    ∑ i, charge p c i = ∑ i, ∑ v, if p i = some v then c v else 0 := by
      apply sum_congr rfl
      intro i _
      cases h : p i with
      | none => simp [charge, h]
      | some v => simp [charge, h]
    _ = ∑ v, ∑ i, if p i = some v then c v else 0 := sum_comm
    _ = ∑ v, ((univ.filter fun i => p i = some v).card : ℝ) * c v := by
      apply sum_congr rfl
      intro v _
      rw [← sum_filter]
      simp
    _ ≤ ∑ v, B * c v := sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hB v) (hc v)
    _ = B * ∑ v, c v := by rw [mul_sum]

lemma sum_work_le (p : ι → Option ι) (c work : ι → ℝ) (B P : ℝ)
    (hc : ∀ i, 0 ≤ c i) (hB0 : 0 ≤ B) (hP : 0 ≤ P)
    (hB : ∀ v, ((univ.filter fun i => p i = some v).card : ℝ) ≤ B)
    (hw : ∀ i, work i ≤ P * (c i + charge p c i + charge p (charge p c) i)) :
    ∑ i, work i ≤ (1 + B + B^2) * P * ∑ i, c i := by
  have h1 := sum_charge_le p c B hc hB
  have h2 := sum_charge_le p (charge p c) B (charge_nonneg p c hc) hB
  have h3 := mul_le_mul_of_nonneg_left h1 hB0
  calc
    ∑ i, work i ≤ ∑ i, P * (c i + charge p c i + charge p (charge p c) i) :=
      sum_le_sum fun i _ => hw i
    _ = P * ((∑ i, c i) + (∑ i, charge p c i) + (∑ i, charge p (charge p c) i)) := by
      rw [← mul_sum, sum_add_distrib, sum_add_distrib]
    _ ≤ (1 + B + B^2) * P * ∑ i, c i := by
      have hx : (∑ i, c i) + (∑ i, charge p c i) + (∑ i, charge p (charge p c) i) ≤ (1 + B + B^2) * ∑ i, c i := by nlinarith
      have hy := mul_le_mul_of_nonneg_left hx hP
      nlinarith

omit [DecidableEq ι] in
lemma sum_levels_le [Fintype κ] [DecidableEq κ] (level : ι → κ) (m : ι → ℝ)
    (W : ℝ) (h : ∀ k, ∑ i ∈ univ.filter (fun i => level i = k), m i ≤ W) :
    ∑ i, m i ≤ (Fintype.card κ : ℝ) * W := by
  classical
  calc
    ∑ i, m i = ∑ k, ∑ i ∈ univ.filter (fun i => level i = k), m i := by
      simp_rw [sum_filter]
      rw [sum_comm]
      simp
    _ ≤ ∑ _k : κ, W := sum_le_sum fun k _ => h k
    _ = (Fintype.card κ : ℝ) * W := by simp

lemma rehearsal_bound [Fintype κ] [DecidableEq κ] (p : ι → Option ι)
    (level : ι → κ) (H m work : ι → ℝ) (A W B P : ℝ)
    (hH : ∀ i, 0 ≤ H i) (hm : ∀ i, 0 ≤ m i)
    (hA : ∑ i, H i ≤ A)
    (hlevel : ∀ k, ∑ i ∈ univ.filter (fun i => level i = k), m i ≤ W)
    (hB0 : 0 ≤ B) (hP : 0 ≤ P)
    (hB : ∀ v, ((univ.filter fun i => p i = some v).card : ℝ) ≤ B)
    (hw : ∀ i, work i ≤ P * (Real.sqrt (H i * m i) +
      charge p (fun i => Real.sqrt (H i * m i)) i +
      charge p (charge p (fun i => Real.sqrt (H i * m i))) i)) :
    ∑ i, work i ≤ (1 + B + B^2) * P * Real.sqrt A *
      Real.sqrt ((Fintype.card κ : ℝ) * W) := by
  have hs : ∑ i, Real.sqrt (H i * m i) ≤ Real.sqrt A * Real.sqrt ((Fintype.card κ : ℝ) * W) := by
    calc
      ∑ i, Real.sqrt (H i * m i) = ∑ i, Real.sqrt (H i) * Real.sqrt (m i) := by
        apply sum_congr rfl
        intro i _
        exact Real.sqrt_mul (hH i) (m i)
      _ ≤ Real.sqrt (∑ i, H i) * Real.sqrt (∑ i, m i) := Real.sum_sqrt_mul_sqrt_le univ hH hm
      _ ≤ Real.sqrt A * Real.sqrt ((Fintype.card κ : ℝ) * W) :=
        mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt (sum_levels_le level m W hlevel)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hp : 0 ≤ (1 + B + B^2) * P := mul_nonneg (by positivity) hP
  calc
    ∑ i, work i ≤ (1 + B + B^2) * P * ∑ i, Real.sqrt (H i * m i) :=
      sum_work_le p _ work B P (fun i => Real.sqrt_nonneg _) hB0 hP hB hw
    _ ≤ (1 + B + B^2) * P * (Real.sqrt A * Real.sqrt ((Fintype.card κ : ℝ) * W)) := mul_le_mul_of_nonneg_left hs hp
    _ = _ := by ring

end PathPrinting.Recovery
