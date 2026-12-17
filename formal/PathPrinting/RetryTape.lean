module

public import PathPrinting.ChanceProd

@[expose] public section
noncomputable section

namespace PathPrinting.SeedWalk

open scoped BigOperators

variable {A : Type} [Fintype A] [Nonempty A]

theorem chance_all (S : Set A) (k : ℕ) :
    chance {w : Fin k → A | ∀ j, w j ∈ S} = chance S ^ k := by
  classical
  induction k with
  | zero =>
      rw [chance_avg]
      simp [avg_const]
  | succ k ih =>
      rw [chance_avg, avg_cons]
      have h : (fun a : A => avg (fun w : Fin k → A =>
          if (∀ j : Fin (k+1), (Fin.cons a w : Fin (k+1) → A) j ∈ S) then (1:ℝ) else 0)) =
          (fun a => (if a ∈ S then 1 else 0) * chance {w : Fin k → A | ∀ j, w j ∈ S}) := by
        funext a
        by_cases ha : a ∈ S
        · simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, ha, true_and,
            ite_true, one_mul]
          convert (chance_avg {w : Fin k → A | ∀ j, w j ∈ S}).symm using 1
          apply congrArg avg
          funext w
          split_ifs <;> simp_all
        · simp [Fin.forall_fin_succ, ha, avg_const]
      have hmain : avg (fun a : A => avg (fun w : Fin k → A =>
          if Fin.cons a w ∈ {w : Fin (k+1) → A | ∀ j, w j ∈ S} then (1:ℝ) else 0)) =
          avg (fun a => (if a ∈ S then 1 else 0) * chance {w : Fin k → A | ∀ j, w j ∈ S}) := by
        apply congrArg avg
        funext a
        simpa only [Set.mem_ofPred_eq] using congrFun h a
      have ht : (avg (fun a : A => avg (fun w : Fin k → A =>
          if Fin.cons a w ∈ {w : Fin (k+1) → A | ∀ j, w j ∈ S} then (1:ℝ) else 0))) = _ := hmain
      convert ht.trans ?_ using 1
      · apply congrArg avg
        funext a
        apply congrArg avg
        funext w
        split_ifs <;> simp_all
      rw [ih, pow_succ]
      rw [chance_avg]
      unfold avg
      rw [← Finset.sum_mul]
      ring

theorem chance_no_success (S : Set A) (hs : 1/2 ≤ chance S) (k : ℕ) :
    chance {w : Fin k → A | ¬ ∃ j, w j ∈ S} ≤ 1/(2:ℝ)^k := by
  classical
  have hcomp : chance S + chance Sᶜ = 1 := by
    rw [chance_avg, chance_avg, ← avg_const (A := A) (1:ℝ)]
    unfold avg
    rw [← add_div, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a ∈ S <;> simp [ha]
  have hn : 0 ≤ chance Sᶜ := by rw [chance_eq]; positivity
  have hb : chance Sᶜ ≤ (1:ℝ)/2 := by linarith
  have heq : {w : Fin k → A | ¬ ∃ j, w j ∈ S} =
      {w : Fin k → A | ∀ j, w j ∈ Sᶜ} := by
    ext w
    simp
  rw [heq, chance_all]
  simpa [one_div, inv_pow] using pow_le_pow_left₀ hn hb k

end PathPrinting.SeedWalk
