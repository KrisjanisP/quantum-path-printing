module

public import PathPrinting.SingleDrive
public import PathPrinting.SingleClock

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open Dialogue
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G) (n k : ℕ) (x y : V)

abbrev ScanResult := Option (Q.Clock × Option (V × V))

def afterClock : Option Q.Clock → Q.Scan n k Q.ScanResult
  | none => .stop none
  | some i => (Q.driveScan n k i (rounds V) x y).bind fun z => .stop (some (i,z))

def firstScan : Q.Scan n k Q.ScanResult :=
  (Q.clockScan n k 0 (Q.K+1)).bind (Q.afterClock n k x y)

theorem firstScan_once :
    (Q.firstScan n k x y).Once (fun _ => True) := by
  rw [firstScan]
  apply (Q.clockScan_spec n k).1.bind (T := Q.drivePart n k (rounds V))
  · rintro (_|i)
    · trivial
    · exact (Q.follow_block n k i x y).1.bind (T := fun _ => False) (fun _ => trivial)
        (fun _ h => h) (fun _ h => h.elim) (fun _ _ h => h)
  · exact fun _ _ => trivial
  · exact fun _ _ => trivial
  · rintro a ha ⟨f,_,b,hb⟩
    have hn : Q.phaseOf n k a = none := by
      rcases a with ⟨_|p,t⟩ | _
      · rfl
      · exact False.elim ha
      · exact False.elim ha
    cases hn.symm.trans hb

theorem firstScan_eval (w : Q.Observations k × Q.Samples) :
    (Q.firstScan n k x y).eval w = Q.run w.1 w.2 x y := by
  rw [firstScan,eval_bind,((Q.clockScan_spec n k).2 w).1,run]
  cases Q.stop (Q.slice w.1 none) with
  | none => rfl
  | some i =>
    rw [afterClock,eval_bind,drive_eval _ _ _ _ _ _ _ le_rfl]
    rfl

theorem firstScan_work (w : Q.Observations k × Q.Samples) :
    (Q.firstScan n k x y).work w ≤ Q.answerPrice n k ((Q.firstScan n k x y).eval w) := by
  rw [firstScan_eval,firstScan,work_bind,((Q.clockScan_spec n k).2 w).1,
    ((Q.clockScan_spec n k).2 w).2,run]
  cases Q.stop (Q.slice w.1 none) with
  | none => exact le_rfl
  | some i =>
    rw [afterClock,work_bind,work,Nat.add_zero]
    exact Nat.add_le_add_left ((Q.follow_block n k i x y).2 w) _

end PathPrinting.Forest.Search
