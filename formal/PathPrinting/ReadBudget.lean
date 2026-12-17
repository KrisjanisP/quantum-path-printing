module

public import PathPrinting.ReadLabel

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open Schedule

variable {V I : Type} [Fintype V] [Fintype I] {G : SimpleGraph V}
  (Q : Search G) {r : ℕ}

def most (n : ℕ) (e : Q.Reports I r) : ℕ :=
  Finset.univ.sup (Q.readPrice n e)

theorem read_most (n : ℕ) (a : I) :
    Q.Reads I r n (fun e => Q.result e a) (Q.most n) := by
  apply Reads.weaken (Q.read_result r n a)
  intro e
  exact Finset.le_sup (Finset.mem_univ a)

theorem most_le (T : I → LabelTask V r) (n : ℕ) (e : Q.Reports I r)
    (he : Q.LabelsReady T n e) :
    (Q.most n e : ℝ) ≤ Q.labelBudget r n := by
  classical
  rcases isEmpty_or_nonempty I with hI | hI
  · let := hI
    simp only [most, Finset.univ_eq_empty, Finset.sup_empty]
    unfold labelBudget
    simp only [bot_eq_zero, Nat.cast_zero]
    positivity
  · let := hI
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup
      (Finset.univ : Finset I) Finset.univ_nonempty (Q.readPrice n e)
    obtain ⟨i, hi, _, _, _, hb⟩ := he a
    unfold most
    rw [ha]
    simpa [readPrice, hi] using hb

omit [Fintype V] in
theorem most_cap (n : ℕ) (e : Q.Reports I r) :
    Q.most n e ≤ (r+1)*(n*(156*tick Q.K)) := by
  classical
  unfold most
  apply Finset.sup_le
  intro a _
  unfold readPrice
  cases h : Q.response e a with
  | none =>
    have hp : prefixCost n (Q.K+1) ≤ memberWork r n Q.K := by
      unfold prefixCost memberWork
      exact Nat.mul_le_mul_left n (Nat.le_add_right _ _)
    exact hp.trans (member_work_le r n Q.K)
  | some p =>
    obtain ⟨i, out⟩ := p
    apply (member_work_le r n i).trans
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_right (by decide)
      (Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt))

end PathPrinting.Forest.Search
