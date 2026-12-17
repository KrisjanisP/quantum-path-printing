module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PathPrinting.Events

variable {I E : Type*} [Fintype I]

noncomputable def mask (tag : I → Option E) (S : Set (Option E))
    (w : EuclideanSpace ℝ I) : EuclideanSpace ℝ I :=
  by classical exact WithLp.toLp 2 (fun i => if tag i ∈ S then w i else 0)

noncomputable def outcome (tag : I → Option E) (w : EuclideanSpace ℝ I)
    (S : Set (Option E)) : ℝ :=
  by classical exact ‖mask tag S w‖ ^ 2 + if none ∈ S then 1 - ‖w‖ ^ 2 else 0

theorem outcome_eq_sum (tag : I → Option E) (w : EuclideanSpace ℝ I)
    (S : Set (Option E)) :
    outcome tag w S = (by classical exact
      (∑ i ∈ Finset.univ.filter (fun i => tag i ∈ S), (w i) ^ 2) +
        (if none ∈ S then 1 - ‖w‖ ^ 2 else 0)) := by
  classical
  simp only [outcome, EuclideanSpace.real_norm_sq_eq, Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : tag i ∈ S <;> simp [mask, h]

private theorem mask_sq_add_compl (tag : I → Option E) (S : Set (Option E))
    (w : EuclideanSpace ℝ I) :
    ‖mask tag S w‖ ^ 2 + ‖mask tag Sᶜ w‖ ^ 2 = ‖w‖ ^ 2 := by
  classical
  simp only [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases h : tag i ∈ S <;> simp [mask, h]

private theorem mask_norm_le (tag : I → Option E) (S : Set (Option E))
    (w : EuclideanSpace ℝ I) : ‖mask tag S w‖ ≤ ‖w‖ := by
  have h := mask_sq_add_compl tag S w
  nlinarith [sq_nonneg ‖mask tag Sᶜ w‖, norm_nonneg (mask tag S w), norm_nonneg w]

omit [Fintype I] in
private theorem mask_sub (tag : I → Option E) (S : Set (Option E))
    (w v : EuclideanSpace ℝ I) : mask tag S w - mask tag S v = mask tag S (w-v) := by
  classical
  ext i
  by_cases h : tag i ∈ S <;> simp [mask, h]

theorem outcome_compl (tag : I → Option E) (w : EuclideanSpace ℝ I)
    (S : Set (Option E)) : outcome tag w Sᶜ = 1 - outcome tag w S := by
  classical
  have h := mask_sq_add_compl tag S w
  by_cases hn : none ∈ S <;> simp [outcome, hn] <;> linarith

theorem outcome_mem_Icc (tag : I → Option E) (w : EuclideanSpace ℝ I)
    (S : Set (Option E)) (hw : ‖w‖ ≤ 1) : outcome tag w S ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  have hsq : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
  have hnon : ∀ T, 0 ≤ outcome tag w T := by
    intro T
    by_cases hn : none ∈ T <;> simp [outcome, hn] ; nlinarith [sq_nonneg ‖mask tag T w‖]
  constructor
  · exact hnon S
  · have hc := hnon Sᶜ
    rw [outcome_compl] at hc
    linarith

private theorem mask_sq_error (tag : I → Option E) (S : Set (Option E))
    (w v : EuclideanSpace ℝ I) (hw : ‖w‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |‖mask tag S w‖ ^ 2 - ‖mask tag S v‖ ^ 2| ≤ 2 * ‖w-v‖ := by
  have ha := mask_norm_le tag S w
  have hb := mask_norm_le tag S v
  have hd := abs_norm_sub_norm_le (mask tag S w) (mask tag S v)
  rw [mask_sub] at hd
  have hc := mask_norm_le tag S (w-v)
  have hdiff : |‖mask tag S w‖ - ‖mask tag S v‖| ≤ ‖w-v‖ := le_trans hd hc
  rw [show ‖mask tag S w‖ ^ 2 - ‖mask tag S v‖ ^ 2 =
      (‖mask tag S w‖ - ‖mask tag S v‖) * (‖mask tag S w‖ + ‖mask tag S v‖) by ring,
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  nlinarith [norm_nonneg (w-v), abs_nonneg (‖mask tag S w‖ - ‖mask tag S v‖),
    mul_nonneg (sub_nonneg.mpr hdiff) (add_nonneg (norm_nonneg (mask tag S w)) (norm_nonneg (mask tag S v))),
    mul_nonneg (norm_nonneg (w-v)) (by linarith : 0 ≤ 2 - (‖mask tag S w‖ + ‖mask tag S v‖))]

theorem outcome_error (tag : I → Option E) (w v : EuclideanSpace ℝ I)
    (S : Set (Option E)) (hw : ‖w‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |outcome tag w S - outcome tag v S| ≤ 2 * ‖w-v‖ := by
  classical
  by_cases hn : none ∈ S
  · have h := mask_sq_error tag Sᶜ w v hw hv
    have hew := outcome_compl tag w S
    have hev := outcome_compl tag v S
    have hn' : none ∉ Sᶜ := by simpa using hn
    simp only [outcome, hn', ite_false, add_zero] at hew hev
    have : outcome tag w S - outcome tag v S =
        -(‖mask tag Sᶜ w‖ ^ 2 - ‖mask tag Sᶜ v‖ ^ 2) := by
      simp only [outcome, hn, ite_true] at *
      linarith
    rw [this, abs_neg]
    exact h
  · simpa [outcome, hn] using mask_sq_error tag S w v hw hv

end PathPrinting.Events
