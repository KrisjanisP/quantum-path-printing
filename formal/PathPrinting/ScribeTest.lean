module

public import PathPrinting.ScribePrint

@[expose] public section
noncomputable section
namespace PathPrinting.Scribe.Retry

open SeedWalk
variable {V A S : Type} [Fintype A] [Nonempty A] (P : Retry V A S)

theorem law_succ (i : ℕ) :
    (P.law (i+1)).send done =
      (uniformCall A).seq fun a => (P.test a).seq (P.choose i a) := by
  rw [law,freshTrials,Paid.send_seq]
  congr 1
  funext a
  rw [Paid.send_seq]
  congr 1
  funext b
  cases b <;> rfl

theorem resumes {i : ℕ} (hi : i ≤ P.count) : P.Resumes i := by
  induction i with
  | zero =>
    intro k hk
    obtain _|k := k
    · unfold budget at hk; omega
    rw [run_succ,law,freshTrials,Paid.send_ret]
    have h : P.step (P.draw 0) = Paid.ret (.inl true) := by
      simp only [draw,step,counter_val (Nat.zero_le _)]
    rw [h,Paid.ret_seq]
    rfl
  | succ i ih =>
    have hi' : i ≤ P.count := by omega
    have hr := ih hi'
    intro k hk
    have hb : P.budget i + P.fuel + 2 ≤ k := by
      unfold budget at *
      rw [Nat.mul_succ] at hk
      omega
    obtain _|k := k
    · omega
    rw [run_succ,P.step_draw hi,Paid.seq_assoc,law_succ]
    congr 1
    funext a
    rw [Paid.seq_send,test,Paid.seq_assoc]
    congr 1
    funext b
    cases b
    · simp only [beginPass,Bool.false_eq_true,↓reduceIte,respond_none,Paid.ret_seq,choose]
      exact hr k (by omega)
    · simp only [beginPass,↓reduceIte,respond_none,Paid.seq_send]
      exact P.test_run hi' hr le_rfl (by omega) a P.start

/-- Every attempt uses just one current random symbol. The identity
includes the entire stream and price, without a correctness premise. -/
theorem run_eq {k : ℕ} (hk : P.budget P.count ≤ k) :
    P.step.run k (P.draw P.count) = (P.law P.count).send done :=
  P.resumes le_rfl k hk

end PathPrinting.Scribe.Retry
