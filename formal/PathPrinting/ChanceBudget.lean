module

public import PathPrinting.ChanceProd

@[expose] public section
noncomputable section

namespace PathPrinting.SeedWalk

open scoped BigOperators

variable {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

theorem chance_over (X : A → ℝ) (b : ℝ) (hb : 0 < b) (hx : ∀ a, 0 ≤ X a)
    (hm : avg X ≤ b/16) : chance {w : A × B | b < X w.1} ≤ 1/16 := by
  classical
  have hfirst : chance {w : A × B | b < X w.1} = chance {a | b < X a} := by
    rw [chance_fibers, chance_avg]
    congr 1
    funext a
    by_cases ha : b < X a <;> simp [ha, chance_avg, avg_const]
  rw [hfirst, chance_avg]
  simp only [Set.mem_ofPred_eq]
  have hbound : avg (fun a => (if b < X a then 1 else 0) * b) ≤ avg X := by
    unfold avg
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro a _
    by_cases ha : b < X a
    · simpa [ha] using le_of_lt ha
    · simpa [ha] using hx a
  have heq : avg (fun a => (if b < X a then 1 else 0) * b) =
      avg (fun a => if b < X a then 1 else 0) * b := by
    unfold avg
    rw [← Finset.sum_mul]
    ring
  rw [heq] at hbound
  nlinarith

theorem chance_uncondition (S E : Set A) (p : ℝ) (hspos : 0 < chance S)
    (he : chance (S ∩ E) / chance S ≤ p) : chance (S ∩ E) ≤ p := by
  classical
  have hnon : 0 ≤ chance (S ∩ E) := by rw [chance_eq]; positivity
  have hp : 0 ≤ p := le_trans (div_nonneg hnon (le_of_lt hspos)) he
  have hsone : chance S ≤ 1 := by
    rw [chance_avg]
    have h : avg (fun a => if a ∈ S then (1:ℝ) else 0) ≤ avg (fun _ : A => 1) := by
      unfold avg
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Finset.sum_le_sum
      intro a _
      split_ifs <;> norm_num
    simpa [avg_const] using h
  have h := (div_le_iff₀ hspos).mp he
  nlinarith

theorem chance_ready (S E F : Set A) (p : ℝ) (hs : 15/16 ≤ chance S)
    (he : chance (S ∩ E) / chance S ≤ p) (hf : chance F ≤ 1/16) :
    7/8 - p ≤ chance {w | w ∈ S ∧ w ∉ E ∧ w ∉ F} := by
  classical
  have hep := chance_uncondition S E p (by linarith) he
  have hsum : chance S ≤ chance (S ∩ E) + chance F +
      chance {w | w ∈ S ∧ w ∉ E ∧ w ∉ F} := by
    simp only [chance_avg]
    unfold avg
    rw [← add_div, ← add_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro a _
    by_cases ha : a ∈ S <;> by_cases he : a ∈ E <;> by_cases hf : a ∈ F <;>
      simp [ha, he, hf]
  linarith

end PathPrinting.SeedWalk
