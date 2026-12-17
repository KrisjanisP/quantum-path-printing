module

public import PathPrinting.ContestLaw
public import PathPrinting.PaidSwap
public import PathPrinting.Reindex
public import PathPrinting.BallSamples

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Paid

variable {A : Type}

def playFresh (cmp : A → A → Paid A) (p : Paid (Option A)) :
    ℕ → Option A → Paid (Option A)
  | 0, s => ret s
  | n+1, s => p.seq fun v => (playNext cmp s v).seq (playFresh cmp p n)

theorem playFresh_eq (cmp : A → A → Paid A) (p : Paid (Option A))
    (n : ℕ) (s : Option A) :
    playFresh cmp p n s = ((collect n (fun _ => p)).seq fun d => playRow cmp n d s) := by
  induction n generalizing s with
  | zero => simp [playFresh, collect, playRow, ret_seq]
  | succ n ih =>
    simp only [playFresh, collect, seq_assoc, seq_send]
    congr 1
    funext v
    rw [show playFresh cmp p n =
        (fun x => (collect n (fun _ => p)).seq fun d => playRow cmp n d x) from funext ih]
    rw [seq_swap]
    congr 1

theorem playFresh_none (cmp : A → A → Paid A) (n : ℕ) (s : Option A) :
    playFresh cmp (ret none) n s = ret s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    cases s <;> simp [playFresh, playNext, ret_seq, ih]

end PathPrinting.Electrical
