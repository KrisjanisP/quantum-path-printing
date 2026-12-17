module

public import PathPrinting.ContestStage
public import PathPrinting.ContestLimit

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Dial
open SimpleGraph GraphFlow Paid

variable {V : Type} [Fintype V] (C : Dial V) (D : SimpleGraph V) (x y : V)
  (R : Rules) (b : Batch) (call : Backup D)

/-- First row for the threshold, then a loop with one current winner.
A failed rank exits before the first fresh trial. -/
def chooseFresh : Paid (Option (V × V)) :=
  (C.cut D x y R b).seq fun
    | none => ret none
    | some w =>
      (playFresh (duel call) (C.newEntry D x y R b w) b.count none).send
        (Option.map (direction D))

omit [Fintype V] in
theorem empty_scan (n : ℕ) :
    tournament call (n := n) (fun _ => none) = ret none := by
  have h : playRow (duel call) n (fun _ => none) none = ret none := by
    induction n with
    | zero => rfl
    | succ n ih => rw [playRow,playNext,ret_seq,ih]
  rw [tournament,h,send_ret]
  rfl

theorem chooseFresh_eq :
    C.chooseFresh D x y R b call =
      ((C.admission D x y R b).seq fun a =>
        (C.judgeRow D x y (2^b.K) R a).seq fun z =>
          tournament call (fun i => survives (z i))) := by
  rw [chooseFresh,admission,seq_assoc]
  congr 1
  funext t
  cases t with
  | none =>
    simp only [ret_seq,empty_judgement,survives,empty_scan]
  | some w =>
    change (playFresh _ _ _ _).send _ = _
    rw [playFresh_eq,← entryRow_eq,send_seq,seq_send,seq_assoc]
    rfl

end PathPrinting.Electrical.Dial
