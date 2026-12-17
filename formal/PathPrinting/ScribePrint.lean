module

public import PathPrinting.ScribeRetry

@[expose] public section
noncomputable section
namespace PathPrinting.Scribe.Retry

variable {V A S : Type} [Fintype A] [Nonempty A] (P : Retry V A S)

def printed (w : Bool × List V) := done w.2

/-- In the final pass every write reaches the output, including a write
immediately before a failed check. The pass status is discarded. -/
theorem print_run {i j k : ℕ} (hi : i ≤ P.count) (hj : j ≤ P.fuel) (hk : j < k)
    (a : A) (s : S) :
    P.step.run k (P.busy i a true j s) = ((P.pass a true).run j s).send printed := by
  induction j generalizing k s with
  | zero =>
    obtain _|k := k
    · omega
    rw [run_succ,P.step_zero hi,Paid.ret_seq,run,Paid.send_ret]
    rfl
  | succ j ih =>
    obtain _|k := k
    · omega
    rw [run_succ,P.step_next hi hj,Paid.seq_send,run_succ,Paid.send_seq]
    congr 1
    funext z
    rcases z with b|⟨v,y⟩
    · rw [respond,Paid.send_ret]
      rfl
    · simp only [advance,↓reduceIte,respond]
      rw [ih (by omega) (by omega),Paid.send_send,Paid.send_send]
      rfl

def choose (i : ℕ) (a : A) (ok : Bool) :=
  if ok then (P.emit a).send done else (P.law i).send done

def Resumes (i : ℕ) : Prop :=
  ∀ k, P.budget i ≤ k → P.step.run k (P.draw i) = (P.law i).send done

theorem finish_run {i k : ℕ} (hi : i ≤ P.count) (hr : P.Resumes i)
    (hk : P.budget i ≤ k) (a : A) (ok : Bool) :
    P.step.respond k (P.finish i a false ok) = P.choose i a ok := by
  cases ok
  · simp only [finish,Bool.false_eq_true,↓reduceIte,respond_none,hr k hk,choose]
  · have hf : P.fuel < k := by unfold budget at hk; omega
    simp only [finish,↓reduceIte,Bool.false_eq_true,respond,choose,emit]
    rw [P.print_run hi le_rfl hf,Paid.send_send,Paid.send_send]
    rfl

/-- Silent mode ignores every candidate write. Only the Boolean halt
value affects the choice of printing or returning to the draw state. -/
theorem test_run {i j k : ℕ} (hi : i ≤ P.count) (hr : P.Resumes i)
    (hj : j ≤ P.fuel) (hk : P.budget i + j < k) (a : A) (s : S) :
    P.step.run k (P.busy i a false j s) =
      ((P.pass a false).run j s).seq (fun w => P.choose i a w.1) := by
  induction j generalizing k s with
  | zero =>
    obtain _|k := k
    · omega
    rw [run_succ,P.step_zero hi,Paid.ret_seq,run,Paid.ret_seq]
    exact P.finish_run hi hr (by omega) a false
  | succ j ih =>
    obtain _|k := k
    · omega
    rw [run_succ,P.step_next hi hj,Paid.seq_send,run_succ,Paid.seq_assoc]
    congr 1
    funext z
    rcases z with b|⟨v,y⟩
    · simp only [advance,respond,Paid.ret_seq]
      exact P.finish_run hi hr (by omega) a b
    · simp only [advance,Bool.false_eq_true,↓reduceIte,respond_none]
      rw [respond,Paid.seq_send]
      exact ih (k := k) (by omega) (by omega) y

end PathPrinting.Scribe.Retry
