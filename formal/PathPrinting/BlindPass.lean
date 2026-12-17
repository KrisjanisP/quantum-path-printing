module

public import PathPrinting.Reindex
public import PathPrinting.WordLaw

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Meter

open SimpleGraph Hash Direction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}
  (D : Meter Q r L) (q : G.Walk Q.source Q.target)

def shiftMove (q : G.Walk Q.source Q.target) (a : Move Q r L) : Move (Q.reindex q) r L :=
  a.map fun z => (z.1.reindex q,z.2)

def shiftReply (q : G.Walk Q.source Q.target) (a : Transition Q r L) :
    Transition (Q.reindex q) r L := a.map fun z => (z.1.reindex q,z.2)

theorem reindex_step (x : Q.Control r L) :
    (D.reindex q).step (x.reindex q) = (D.step x).send (shiftMove q) := by
  rcases x with ⟨phase,s,A,x⟩
  cases phase with
  | enter =>
    simp only [Control.reindex,step,show (Q.reindex q).m = Q.m from rfl]
    split
    · rw [Paid.send_ret]; rfl
    split
    · simp only [descend,reindex_boundary,reindex_prepare,reindex_code,Paid.send_seq,
        Paid.send_send]
      congr 1
      funext e
      congr 1
      funext b
      congr 1
      funext a
      simp only [show (Q.reindex q).L = Q.L from rfl,show (Q.reindex q).N = Q.N from rfl]
      split <;> rfl
    · rw [Paid.send_ret]; rfl
  | back =>
    rcases s with _ | ⟨⟨_ | _ | n,tag⟩,s⟩
    · simp only [Control.reindex,step,Paid.send_ret,shiftMove,Option.map_none]
    · simp only [Control.reindex,step,Paid.send_ret,shiftMove,Option.map_none]
    · simp only [Control.reindex,step,Paid.send_ret,shiftMove,Option.map_some]
      rfl
    · simp only [Control.reindex,step,sibling,reindex_boundary,reindex_cross,
        Paid.send_seq,Paid.send_send]
      congr 1
      funext e
      congr 1
      funext a
      cases a <;> rfl

omit [Fintype V] in
theorem reindex_visit (x : Q.Control r L) :
    (x.reindex q).visit = x.visit := by
  rcases x with ⟨_ | _,s,A,x⟩ <;> rfl

theorem reindex_guard (B : ℕ) (write : Bool) (x : Q.Control r L) (n : ℕ) :
    (D.reindex q).guard B write (x.reindex q) n =
      (D.guard B write x n).send (shiftReply q) := by
  simp only [guard,reindex_visit,show Calls.charge (Q.reindex q) = Calls.charge Q from rfl]
  split
  · rw [reindex_step,Paid.send_send,Paid.send_send]
    congr 1
    funext a
    cases a <;> rfl
  · rw [Paid.send_ret]; rfl

/-- Even replacing the route by an arbitrary walk (not necessarily
simple) cannot change the measured suffix law or its bill. -/
theorem reindex_play (lim : Limits) (B : ℕ) (write : Bool) (fuel : ℕ)
    (x : Q.Control r L) (n : ℕ) :
    (D.reindex q).play lim B write fuel (x.reindex q) n = D.play lim B write fuel x n := by
  classical
  induction fuel generalizing x n with
  | zero => rfl
  | succ fuel ih =>
    rw [play,play]
    have hf : (x.reindex q).Fits lim = x.Fits lim := rfl
    have hz : stopped B (x.reindex q) n = stopped B x n := by
      rw [stopped,stopped,reindex_visit]
      rfl
    simp only [hf]
    split
    · rw [reindex_guard,Paid.seq_send]
      congr 1
      funext z
      rcases z with _ | ⟨y,m,head⟩
      · exact congrArg Paid.ret hz
      · simp only [shiftReply,Option.map_some,ih]
    · rfl

theorem reindex_run (T a : ℕ) (write : Bool) :
    (D.reindex q).run T a write = D.run T a write :=
  D.reindex_play q _ _ _ _ (Q.start r L) _

end PathPrinting.Forest.CutPlan.Meter
