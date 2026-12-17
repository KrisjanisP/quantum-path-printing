module

public import PathPrinting.Tally
public import PathPrinting.RowHead

@[expose] public section
noncomputable section
namespace PathPrinting

open Confidence MeasureTheory

theorem ticket_chain {X Y : Type} (p : PMF X) (q : X → PMF Y) (w s : ℕ) :
    ticket (p.bind q) (w+s) = (ticket p w).seq (fun x => ticket (q x) s) := by
  simp only [ticket,Paid.seq,PMF.map_bind,PMF.bind_map,PMF.map_comp,Function.comp_def]

namespace Recipe

variable {P : Pricing} {A : Type} (ν : Measure Bool) [IsProbabilityMeasure ν] {w : ℕ}

theorem tally_law (ok : P Bool ν.toPMF w) (n : ℕ) (f : ℝ → Recipe P A)
    (k : ℕ) (a : Fin (n+1)) (h : a.val+k ≤ n) :
    (tally ok n f k a h).law =
      (ticket ((iidRow ν k).map fun x => ((a.val + hitsIn x : ℕ):ℝ) / n) (k*w)).seq
        (fun z => (f z).law) := by
  induction k generalizing a with
  | zero =>
    simp only [tally,iidRow_zero,ticket,PMF.pure_map,zero_mul]
    rw [show hitsIn (fun _ : Fin 0 => false) = 0 by simp [hitsIn],Nat.add_zero a.val]
    exact (Paid.ret_seq ((a.val:ℝ) / n) (fun z => (f z).law)).symm
  | succ k ih =>
    rw [tally,law,iidRow_succ,PMF.map_bind,Nat.succ_mul,Nat.add_comm (k*w),
      ticket_chain,Paid.seq_assoc]
    congr 1
    funext b
    rw [ih,PMF.map_comp]
    simp only [Function.comp_def,hitsIn_cons,bump,Nat.add_assoc]

/-- In the continuation, only the sample mean is observable. The
null row returns zero by the same division convention as `meanOf`. -/
theorem measure_row (ok : P Bool ν.toPMF w) (n : ℕ) (f : ℝ → Recipe P A) :
    (tally ok n f n 0 (by simp)).law =
      (ticket ((iidRow ν n).map meanOf) (n*w)).seq (fun z => (f z).law) := by
  rw [tally_law ν]
  simp only [Fin.val_zero,Nat.zero_add,funext (@meanOf_hits n)]

end Recipe
end PathPrinting
