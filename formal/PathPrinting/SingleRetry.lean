module

public import PathPrinting.SingleAttempt

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open Dialogue
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G) (n k : ℕ)
  (i : Q.Clock) (f : Fin (rounds V)) (j : Q.Scale) (x y : V)

def drawCheck (t : Fin k) : Q.Scan n k (Option (V × V)) :=
  .ask (.inr ((f,i,j,x,y),t)) (Q.attemptScan n k (some (f,.inr t)) i j x y)

theorem draw_block (t : Fin k) :
    (Q.drawCheck n k i f j x y t).Block (Q.area n k (some (f,.inr t)))
      (Q.rate i + 5*(n*Q.rate i)) := by
  constructor
  · refine ⟨rfl,fun d => (Q.attempt_block n k (some (f,.inr t)) i j x y d).1.mono ?_⟩
    rintro _ ⟨_,rfl⟩
    exact ⟨rfl,by intro h; cases h⟩
  · intro w
    change Schedule.steps (longClock i) 17 +
      (Q.attemptScan n k (some (f,.inr t)) i j x y (w.2 (f,i,j,x,y) t.val)).work w ≤ _
    exact Nat.add_le_add (show Schedule.steps (longClock i) 17 ≤ Q.rate i from le_max_right _ _)
      ((Q.attempt_block n k _ i j x y _).2 w)

theorem draw_eval (t : Fin k) (w : Q.Observations k × Q.Samples) :
    (Q.drawCheck n k i f j x y t).eval w =
      Q.checkDraw w.1 i f j x y (t.val,w.2 (f,i,j,x,y) t.val) := by
  change (Q.attemptScan n k (some (f,.inr t)) i j x y (w.2 (f,i,j,x,y) t.val)).eval w = _
  rw [attempt_eval]
  simp only [checkDraw,trial,dite_eq_left t.isLt,Fin.eta]

def retryPart (s : ℕ) (a : Q.Address n k) : Prop :=
  ∃ t : Fin k, s ≤ t.val ∧ Q.area n k (some (f,.inr t)) a

/-- Rejecting a draw advances only the retry index. -/
def retryScan (s : ℕ) : ℕ → Q.Scan n k (Option (V × V))
  | 0 => .stop none
  | r+1 => if h : s < k then
      (Q.drawCheck n k i f j x y ⟨s,h⟩).bind fun z =>
        match z with
        | some a => .stop (some a)
        | none => retryScan (s+1) r
    else .stop none

theorem retry_block (s r : ℕ) :
    (Q.retryScan n k i f j x y s r).Block (Q.retryPart n k f s)
      (r*(Q.rate i + 5*(n*Q.rate i))) := by
  induction r generalizing s with
  | zero => exact .stop _ _ _
  | succ r ih =>
    rw [retryScan,Nat.succ_mul,add_comm (r*_)]
    split
    · rename_i h
      apply (Q.draw_block n k i f j x y ⟨s,h⟩).bind (T := Q.retryPart n k f (s+1))
      · rintro (_|uv)
        · exact ih _
        · exact .stop _ _ _
      · exact fun _ ha => ⟨⟨s,h⟩,le_rfl,ha⟩
      · rintro _ ⟨t,ht,ha⟩
        exact ⟨t,by omega,ha⟩
      · rintro _ ha ⟨t,ht,hb⟩
        have he := ha.symm.trans hb
        have hh := Sum.inr.inj (Prod.mk.inj (Option.some.inj he)).2
        have : s = t.val := congrArg Fin.val hh
        omega
    · exact .stop _ _ _

theorem retry_eval (s r : ℕ) (hs : s+r ≤ k) (w : Q.Observations k × Q.Samples) :
    (Q.retryScan n k i f j x y s r).eval w =
      retry (Q.checkDraw w.1 i f j x y) r
        (fun a => (s+a,w.2 (f,i,j,x,y) (s+a))) := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih =>
    rw [retryScan,dite_eq_left (show s < k by omega),eval_bind,draw_eval,retry]
    simp only [Nat.add_zero,← Nat.add_assoc]
    cases Q.checkDraw w.1 i f j x y (s,w.2 (f,i,j,x,y) s) with
    | none =>
      simpa only [Nat.add_assoc,Nat.add_comm 1] using ih (s+1) (by omega)
    | some => rfl

end PathPrinting.Forest.Search
