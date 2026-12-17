module

public import PathPrinting.ShotFold
public import PathPrinting.LightPass

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Paid

variable {P : Inventory} {d k a n : ℕ} {A : Type}

theorem fold_first (v : Fin n → Option A) (s : Option A) :
    (List.finRange n).foldl (fun x i => prefer x (v i)) s = prefer s (firstPass n v) := by
  induction n generalizing s with
  | zero => cases s <;> rfl
  | succ n ih =>
    rw [List.finRange_succ,List.foldl_cons,List.foldl_map,firstPass,
      ih (fun i => v i.succ)]
    cases s <;> rfl

/-- Keep the earliest passing reply in a single register. Later jobs
still run, including their charges and any timeout. -/
def firstJob (n : ℕ) {p : Fin n → Paid (Option A)} (t : ∀ i, Job P d k a (p i)) :
    Job P d k (n*a) ((Paid.collect n p).send (firstPass n)) :=
  (Job.foldJob n t (fun s _ x => prefer s x) none).same (by
    apply congrArg ((Paid.collect n p).send)
    funext v
    exact fold_first v none)

theorem firstJob_law {p : Fin n → Paid (Option A)} (t : ∀ i, Job P d k a (p i)) :
    (firstJob n t).code.flat.law =
      ((Paid.collect n p).send (firstPass n)).map (fun z => (z.1,n*a+k*z.2)) :=
  (firstJob n t).correct

end PathPrinting.Electrical
