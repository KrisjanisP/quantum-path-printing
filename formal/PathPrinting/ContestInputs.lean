module

public import PathPrinting.BallSamples
public import PathPrinting.PaidSwap
public import PathPrinting.Reindex

@[expose] public section
noncomputable section
namespace PathPrinting.Paid

variable {A B : Type} {n : ℕ}

theorem collect_send (p : Fin n → Paid A) (f : Fin n → A → B) :
    (collect n p).send (fun d i => f i (d i)) =
      collect n (fun i => (p i).send (f i)) := by
  induction n with
  | zero =>
    simp only [collect, send_ret]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    simp only [collect, send_seq, send_send, seq_send]
    congr 1
    funext a
    rw [← ih]
    rw [send_send]
    congr 1
    funext v i
    cases i using Fin.cases <;> simp

theorem collect_seq (p : Fin n → Paid A) (f : Fin n → A → Paid B) :
    ((collect n p).seq fun d => collect n (fun i => f i (d i))) =
      collect n (fun i => (p i).seq (f i)) := by
  induction n with
  | zero =>
    simp only [collect, ret_seq]
  | succ n ih =>
    simp only [collect, seq_assoc, seq_send]
    congr 1
    funext a
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [seq_swap]
    congr 1
    funext b
    rw [← ih]
    simp only [send_seq]

end PathPrinting.Paid
