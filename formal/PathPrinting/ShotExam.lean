module

public import PathPrinting.ShotBudget
public import PathPrinting.ShotFold
public import PathPrinting.ShotTally
public import PathPrinting.ShotGate

@[expose] public section
noncomputable section
namespace PathPrinting.FixedRead
open Paid Confidence MeasureTheory

private theorem fold_hits (n m : ℕ) (s : Fin (n+1)) (v : Fin m → Bool) :
    ((List.finRange m).foldl (fun x i => Fin.clamp (x.val + (v i).toNat) n) s).val =
      min n (s.val + hitsIn v) := by
  induction m generalizing s with
  | zero =>
    simpa [hitsIn] using (Nat.min_eq_right (Nat.le_of_lt_succ s.isLt)).symm
  | succ m ih =>
    simp only [List.finRange_succ, List.foldl_cons, List.foldl_map, ih]
    rw [← Fin.cons_self_tail v, hitsIn_cons]
    change min n (min (s.val + (v 0).toNat) n + hitsIn (Fin.tail v)) =
      min n (s.val + ((v 0).toNat + hitsIn (Fin.tail v)))
    omega

/-- Issue the fixed-price readings in order, retaining only the running hit count. -/
def amplify {P : Inventory} {w : ℕ} {μ : PMF Bool} (t : FixedRead P w μ)
    (d k n fee : ℕ) (r : ℝ)
    (cut : Electrical.Board.Cut n := Electrical.Board.rejectCut n r)
    (he : cut = Electrical.Board.rejectCut n r := by rfl) :
    Job P d k (n*w) (Electrical.amplify μ n fee r) :=
  ((Job.foldJob n (fun _ => t.install d k fee)
    (fun s _ b => Fin.clamp (s.val + b.toNat) n) (0 : Fin (n+1))).map
    (Electrical.Board.above cut)).same (by
    rw [he, send_send, Electrical.amplify, chargedRow_collect, PMF.toMeasure_toPMF]
    congr 1
    funext v
    rw [Electrical.Board.above_eq]
    change (decide (1-r/2 ≤
      (((List.finRange n).foldl (fun s i => Fin.clamp (s.val + (v i).toNat) n)
        (0 : Fin (n+1))).val : ℝ) / n)) = decide (1-r/2 ≤ meanOf v)
    rw [fold_hits, meanOf_hits]
    simp only [Fin.val_zero, zero_add, Nat.min_eq_right (Job.hits_le v)])

theorem amplify_law {P : Inventory} {w : ℕ} {μ : PMF Bool} (t : FixedRead P w μ)
    (d k n fee : ℕ) (r : ℝ) :
    (t.amplify d k n fee r).code.flat.law =
      (Electrical.amplify μ n fee r).map (fun z => (z.1,n*w+k*z.2)) :=
  (t.amplify d k n fee r).correct

end PathPrinting.FixedRead
