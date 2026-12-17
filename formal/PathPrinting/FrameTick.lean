module

public import PathPrinting.FrameCode
public import PathPrinting.FrameLift

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Paid SimpleGraph Scribe

variable {V I : Type}

theorem Script.load_step (read : Fetch V I) (f : Script.Loader V I) :
    Script.step (f read) =
      (Script.load read f).send (liftTick (fun g : Script.Loader V I => g read)) := by
  rw [Script.load,send_send]
  refine (send_id _).symm.trans ?_
  congr 1
  funext z
  rcases z with b|⟨a,p⟩ <;> rfl

namespace Spool
variable [DecidableEq V] [Fintype V] (C : Scheme) (G : SimpleGraph V) (c : V → ℕ)
  (slots : List I) (d : ℕ) (D : SimpleGraph V) (read : Fetch V I)

/-- Every data tick implements exactly one script tick, including
unreachable states and arbitrary request replies. -/
theorem render_step (s : State V I d) :
    Script.step (render C G c slots d D read s) =
      (step (reference C G c slots d) D read s).send
        (liftTick (render C G c slots d D read)) := by
  rcases s with ⟨_|⟨x,y⟩,l,hl⟩
  · simp only [render,step,Script.step,send_ret,liftTick]
  simp only [render,step]
  by_cases h : x = y
  · subst y
    rw [Scheme.build_self,Script.pipe,ite_eq_left rfl,ite_eq_left rfl,send_ret]
    exact render_unwind C G c slots d D read l hl
  rw [ite_eq_right h]
  by_cases he : l.length < d
  · rw [dite_eq_left he,show d-l.length = d-(l.length+1)+1 by omega]
    simp only [Scheme.build,h,↓reduceIte,Script.pipe,Script.step,send_send,reference,
      liftTick,render_receive]
  · rw [dite_eq_right he,show d-l.length = 0 by omega]
    simp [Scheme.build,h,Script.pipe,Script.step,send_ret,liftTick]

/-- Script and stack writers meet at the same charged arrow stream.
The map on states simply evaluates each loader on the supplied fetch. -/
theorem writer_step (s : State V I d) :
    (Script.step.surcharge 1) (render C G c slots d D read s) =
      ((runner (reference C G c slots d) C.fee).writer D read s).send
        (liftTick (render C G c slots d D read)) :=
  lift_surcharge _ (render_step C G c slots d D read) 1 s

theorem loader_step (f : Script.Loader V I) :
    (Script.step.surcharge 1) (f read) =
      ((Script.runner (C.build G c slots d) (Script.fuel d) C.fee).writer D read f).send
        (liftTick (fun g : Script.Loader V I => g read)) :=
  lift_surcharge _ (Script.load_step read) 1 f

end Spool
end PathPrinting.Electrical
