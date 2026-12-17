module

public import PathPrinting.ShotTally
public import PathPrinting.BillScan

@[expose] public section
noncomputable section
namespace PathPrinting.Job
open Paid Confidence MeasureTheory

variable {P : Inventory} {d k w : ℕ}

/-- Replace a mean request by a bounded counter, including the empty row. -/
def meanJob (P : Inventory) (d : ℕ) (hk : 0 < k) (ν : Measure Bool)
    [IsProbabilityMeasure ν] (op : P.Item Bool ν.toPMF w) (n : ℕ) :
    Job P d k 0 (ticket ((iidRow ν n).map meanOf) (n*w)) := by
  refine ((tallyJob P d hk op n (0 : Fin (n+1)) (by simp)).map
    (fun z => (z.val : ℝ) / n)).same ?_
  rw [send_send]
  change ((Paid.collect n (fun _ => ν.toPMF.map (fun x => (x,w)))).send _) = _
  rw [← chargedRow_collect]
  simp only [chargedRow,send,ticket,PMF.map_comp,Function.comp_def,Fin.val_zero,Nat.zero_add,
    meanOf_hits]
  rfl

/-- Interpret a single-use dialogue by issuing a supplied job at each
visited address. There is no state for unvisited or previous replies. -/
def reader {Ω A : Type} {q : Menu Ω} {Q : Pricing} (law : ∀ i, PMF (q.Answer i))
    (ok : ∀ i, Q (q.Answer i) (law i) (q.price i))
    (issue : ∀ i, Job P d k 0 (ticket (law i) (q.price i))) (t : Dialogue q A) :
    Job P d k 0 (t.paying law ok (fun _ _ => 0)).law := by
  induction t with
  | stop a => exact pure a
  | ask i next ih =>
    refine ((issue i).seq (b := 0) ih).same ?_
    rw [Dialogue.paying,Recipe.law]
    congr 1
    funext x
    exact (ret_seq () (fun _ => ((next x).paying law ok (fun _ _ => 0)).law)).symm

end PathPrinting.Job
