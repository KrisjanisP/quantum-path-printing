module

public import PathPrinting.ContestInputs
public import PathPrinting.ContestMeet
public import PathPrinting.ContestRun
public import PathPrinting.OrientCall

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Dial
open SimpleGraph GraphFlow Paid

variable {V : Type} [Fintype V] (C : Dial V) (D : SimpleGraph V) (x y : V)
  (R : Rules) (b : Batch)

/-- Once the threshold is known, one trial needs only one new draw,
one score, and the reply of its own direction and balance tests. -/
def atCut (w : ℝ) : Paid (Option D.edgeSet) :=
  Paid.seq ((bandEdges C.P C.c (2^b.K) C.i D x y).map (fun z => (z,b.drawPrice))) fun d =>
    (C.examineScore D x y (2^b.K) d).send fun a =>
      if a ≤ w+2*(5*C.P.θ) then d else none

def newEntry (w : ℝ) :=
  ((C.atCut D x y b w).seq (C.qualify D x y (2^b.K) R)).send survives

theorem filterRow_eq (w : ℝ) :
    C.filterRow D x y b w = collect b.count (fun _ => C.atCut D x y b w) := by
  rw [filterRow,row_collect]
  unfold atCut
  rw [← collect_seq]
  congr 1
  funext d
  rw [probeRow,send_send,← collect_send]
  congr 1
  funext a i
  simp [contenders,i.isLt]

theorem entryRow_eq (w : ℝ) :
    (((C.filterRow D x y b w).seq (C.judgeRow D x y (2^b.K) R)).send
      fun z i => survives (z i)) =
      collect b.count (fun _ => C.newEntry D x y R b w) := by
  rw [filterRow_eq]
  unfold judgeRow newEntry
  rw [collect_seq,collect_send]

theorem empty_judgement (n : ℕ) :
    C.judgeRow D x y (2^b.K) R (n := n) (fun _ => none) = ret (fun _ => none) := by
  induction n with
  | zero =>
    rw [judgeRow,collect]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    unfold judgeRow at ih ⊢
    rw [collect,qualify,ret_seq,ih,send_ret]
    congr 1
    funext i
    cases i using Fin.cases <;> simp

end PathPrinting.Electrical.Dial
