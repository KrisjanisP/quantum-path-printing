module

public import PathPrinting.SharedCredit

@[expose] public section
noncomputable section
namespace PathPrinting.Job
open Paid

variable {P : Inventory} {d k a n : ℕ} {A S : Type}

/-- Issue in index order and pass only the running summary to the suffix.
The vector occurs in the specification, never in the continuation state. -/
def foldJob (n : ℕ) {p : Fin n → Paid A} (t : ∀ i, Job P d k a (p i))
    (step : S → Fin n → A → S) (s : S) :
    Job P d k (n*a) ((Paid.collect n p).send fun v =>
      (List.finRange n).foldl (fun x i => step x i (v i)) s) := by
  induction n generalizing s with
  | zero =>
    rw [Paid.collect,send_ret]
    exact pure s
  | succ n ih =>
    rw [Paid.collect,send_seq,Nat.succ_mul,Nat.add_comm (n*a)]
    apply (t 0).seq
    intro y
    rw [send_send]
    refine (ih (p := fun i => p i.succ) (fun i => t i.succ)
      (fun x i => step x i.succ) (step s 0 y)).same ?_
    simp only [List.finRange_succ,List.foldl_cons,Fin.cons_zero,List.foldl_map,Fin.cons_succ]

theorem foldJob_law {p : Fin n → Paid A} (t : ∀ i, Job P d k a (p i))
    (step : S → Fin n → A → S) (s : S) :
    (foldJob n t step s).code.flat.law =
      ((Paid.collect n p).send fun v => (List.finRange n).foldl (fun x i => step x i (v i)) s).map
        (fun z => (z.1,n*a+k*z.2)) :=
  (foldJob n t step s).correct

end PathPrinting.Job
