module

public import PathPrinting.FrameData

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph Paid

variable {V I : Type}

theorem Script.pipe_assoc (p q r : Script V I) :
    (p.pipe q).pipe r = p.pipe (q.pipe r) := by
  induction p with
  | halt b => cases b <;> rfl
  | put a p ih => simp only [pipe,ih]
  | ask law f ih => simp only [pipe,ih]

theorem Script.pipe_done (p : Script V I) : p.pipe (.halt true) = p := by
  induction p with
  | halt b => cases b <;> rfl
  | put a p ih => simp only [pipe,ih]
  | ask law f ih => simp only [pipe,ih]

namespace Spool
variable [DecidableEq V] [Fintype V] (C : Scheme) (G : SimpleGraph V)
  (c : V → ℕ) (slots : List I) (d : ℕ) (D : SimpleGraph V) (read : Fetch V I)

/-- Reference selection law for the simulation. The runner used by
the data implementation will itself be replaced recursively. -/
def reference : Menu V I d := fun j F a x y =>
  C.choose G c slots F a x y
    (Script.runner (C.build G c slots j.val) (Script.fuel j.val) C.fee)

/-- Remaining work encoded by a stack, used only to compare with
the recursive script. Right frames have already emitted their edge. -/
def pending : List (Frame V I) → Script V I
  | [] => .halt true
  | ⟨_,_,true⟩::l => pending l
  | ⟨a,y,false⟩::l =>
    let e := key a
    let F := (graph D l).deleteEdges {e}
    let r := Runner.remove (access read l) e
    .put a ((C.build G c slots (d-(l.length+1)) F r a.dst y).pipe (pending l))

def render (s : State V I d) : Script V I :=
  match s.active with
  | none => .halt false
  | some (x,y) =>
    (C.build G c slots (d-s.stack.length) (graph D s.stack) (access read s.stack) x y).pipe
      (pending C G c slots d D read s.stack)

theorem render_start (x y : V) :
    render C G c slots d D read (start d x y) = C.build G c slots d D read x y := by
  simp only [render,start,List.length_nil,Nat.sub_zero,graph,access,pending,Script.pipe_done]

theorem render_receive (x y : V) (l : List (Frame V I)) (h : l.length < d)
    (z : Option (Arrow V I)) :
    render C G c slots d D read (receive x y l h z) =
      (Scheme.descend (C.build G c slots (d-(l.length+1)))
        (graph D l) (access read l) x y z).pipe (pending C G c slots d D read l) := by
  cases z with
  | none => rfl
  | some a =>
    rw [Scheme.descend,Script.pipe_assoc]
    rfl

theorem render_unwind (l : List (Frame V I)) (h : l.length ≤ d) :
    Script.step (pending C G c slots d D read l) =
      ret (Scribe.liftTick (render C G c slots d D read) (unwind l h)) := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    rcases f with ⟨a,y,_|_⟩
    · rfl
    · exact ih (by simp only [List.length_cons] at h; omega)

end Spool
end PathPrinting.Electrical
