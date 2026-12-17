module

public import PathPrinting.TableStack

@[expose] public section
noncomputable section
namespace PathPrinting.Balls.Table
open Paid

variable {V : Type} [LinearOrder V] (ask : Node V)

/-- Meaning of a stack given the as-yet unmerged result of its child.
The right call draws freshly, after the left table has returned. -/
def resume : List (Frame V) → Grid V → Paid (Grid V)
  | [], g => ret g
  | .left n X Z Y :: fs, g =>
    (build ask n Z Y).seq fun r => resume fs (merge X Z Y g r)
  | .right X Z Y l :: fs, g => resume fs (merge X Z Y l g)

def value : State V → Paid (Grid V)
  | .enter n X Y fs => (build ask n X Y).seq (resume ask fs)
  | .leave g fs => resume ask fs g

theorem value_start (n : ℕ) (X Y : Finset V) :
    value ask (.enter n X Y []) = build ask n X Y := by
  rw [value]
  exact seq_ret _

theorem value_done {s : State V} {g : Grid V} (h : output s = some g) :
    value ask s = ret g := by
  cases s with
  | enter => contradiction
  | leave q fs =>
    cases fs with
    | nil =>
      obtain rfl : q = g := Option.some.inj h
      rfl
    | cons => contradiction

/-- The one-step expansion preserves the result and all remaining
charges. This equation also covers the empty or invalid split. -/
theorem value_step (s : State V) : (step ask s).seq (value ask) = value ask s := by
  cases s with
  | enter n X Y fs =>
    cases n with
    | zero => simp only [step,value,build,ret_seq]
    | succ n =>
      rw [step,seq_send,value,build,seq_assoc]
      apply seq_congr
      rintro (g|Z) _ _
      · simp only [descend,value,ret_seq]
      · by_cases h : Z.Nonempty
        · simp only [descend,ite_eq_left h,dite_eq_left h,value,seq_assoc,seq_send]
          apply seq_congr
          intro g _ _
          simp only [resume,merge,dite_eq_left h]
        · simp only [descend,ite_eq_right h,dite_eq_right h,value,ret_seq]
  | leave g fs =>
    cases fs with
    | nil => exact ret_seq _ _
    | cons f fs =>
      cases f <;> simp only [step,ret_seq,value,resume]

end PathPrinting.Balls.Table
