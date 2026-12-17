module

public import PathPrinting.BallTree
public import PathPrinting.BallSamples

@[expose] public section
noncomputable section
namespace PathPrinting.Paid

theorem collect_ensures {A : Type} {n : ℕ} (p : Fin n → Paid A)
    (P : Fin n → A → Prop) (cost : Fin n → A → ℝ) {δ : ℝ} (hd : 0 ≤ δ)
    (h : ∀ i, Ensures (p i) (fun a t => P i a ∧ t ≤ cost i a) δ) :
    Ensures (collect n p)
      (fun a t => (∀ i, P i (a i)) ∧ t ≤ ∑ i, cost i (a i)) (n*δ) := by
  induction n with
  | zero =>
    apply ensures_ret
    · simp
    · simp
  | succ n ih =>
    have htail := ih (fun i => p i.succ) (fun i => P i.succ)
      (fun i => cost i.succ) (fun i => h _)
    rw [collect, Nat.cast_succ, add_mul, one_mul, add_comm _ δ]
    apply (h 0).seq (by positivity)
    intro a t ha
    apply htail.send
    intro v s hv
    constructor
    · intro i
      cases i using Fin.cases with
      | zero => simpa using ha.1
      | succ i => simpa using hv.1 i
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact add_le_add ha.2 hv.2

end PathPrinting.Paid
