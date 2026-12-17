module

public import PathPrinting.PortFetch

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Dial
open Paid SimpleGraph

variable {V I : Type} [Fintype V] (C : Dial V) (D : SimpleGraph V) (x y : V)

def portRow (F : Feed V I) (K n k fee : ℕ) :=
  (collect n (fun _ => C.pickUp D x y F (2^K) fee)).seq fun d =>
    let a := fun i => (d i).map Prod.fst
    (C.bypassCounts D K a).send fun z => (d,Board.retainCounts a k z)

theorem portRow_eq {F : Feed V I} {f : V → V → I} (h : Reads F D f)
    (K n k fee : ℕ) :
    C.portRow D x y F K n k fee =
      (C.orderedRow D x y K n k fee).send
        (fun z => ((fun i => (z.1 i).map (Stamped.tag f)),z.2)) := by
  unfold portRow orderedRow
  simp_rw [C.pickUp_eq D x y h]
  rw [← collect_send, ← C.row_collect, seq_send, send_seq]
  congr 1
  funext d
  have ha : (fun i => ((d i).map (Stamped.tag f)).map Prod.fst) = d := by
    funext i
    cases d i <;> rfl
  rw [ha, send_send]

def portCut (F : Feed V I) (R : Rules) (b : Batch) :=
  (collect b.count (fun _ => C.pickUp D x y F (2^b.K) b.drawPrice)).seq fun d =>
    let a := fun i => (d i).map Prod.fst
    (C.scoreCounts D x y (2^b.K) a).send (Board.rankCounts a (b.keep R))

theorem portCut_eq {F : Feed V I} {f : V → V → I} (h : Reads F D f)
    (R : Rules) (b : Batch) :
    C.portCut D x y F R b = C.orderedCut D x y R b := by
  unfold portCut orderedCut
  simp_rw [C.pickUp_eq D x y h]
  rw [← collect_send, ← C.row_collect, seq_send]
  congr 1
  funext d
  have ha : (fun i => ((d i).map (Stamped.tag f)).map Prod.fst) = d := by
    funext i
    cases d i <;> rfl
  rw [ha]

end PathPrinting.Electrical.Dial
