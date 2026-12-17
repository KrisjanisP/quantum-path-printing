module

public import PathPrinting.ArborCountMark
public import PathPrinting.ArborCountScan

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search
open Dialogue
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G) (n k : ℕ)
  (i : Q.Clock) (f : Fin (rounds V)) (j : Q.Scale) (x y : V)

def countCheck (t : Fin k) : Q.CountScan n k (Option (V × V)) :=
  .ask (.inr ((f,i,j,x,y),t)) (Q.countAttempt n k (some (f,.inr t)) i j x y)

def countRetry (s : ℕ) : ℕ → Q.CountScan n k (Option (V × V))
  | 0 => .stop none
  | r+1 => if h : s < k then
      (Q.countCheck n k i f j x y ⟨s,h⟩).bind fun z =>
        match z with
        | some a => .stop (some a)
        | none => countRetry (s+1) r
    else .stop none

def countSplit : Q.CountScan n k (Option (V × V)) :=
  (Q.countClimb n k i f x y).bind fun scale => Q.countRetry n k i f scale x y 0 k

def countMove : Option (V × V) → Q.CountScan n k (MovePair V)
  | none => .stop none
  | some (u,v) =>
    (Q.countHit n k i f true x u).bind fun l =>
      if l then .stop (some (false,x,u))
      else if Q.P s(u,v) then .stop (some (true,u,v))
      else .stop (some (false,v,y))

def countRound : Q.CountScan n k (MovePair V) :=
  (Q.countHit n k i f false x y).bind fun b =>
    if b then (Q.countSplit n k i f x y).bind (Q.countMove n k i f x y) else .stop none

variable (hn : 0 < n)
include hn

theorem project_drawCheck (t : Fin k) :
    (Q.edgeCounts n k).project (Q.drawCheck n k i f j x y t) = Q.countCheck n k i f j x y t :=
  congrArg (Dialogue.ask (q := (Q.edgeCounts n k).menu) (.inr ((f,i,j,x,y),t)))
    (funext fun d => Q.project_attempt n k (some (f,.inr t)) i j x y d hn)

theorem project_retry (s r : ℕ) :
    (Q.edgeCounts n k).project (Q.retryScan n k i f j x y s r) =
      Q.countRetry n k i f j x y s r := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih =>
    rw [retryScan,countRetry]
    split
    · rw [Decoder.project_bind,project_drawCheck _ _ _ _ _ _ _ _ hn]
      congr 1
      funext o
      cases o
      · exact ih _
      · rfl
    · rfl

omit hn in
private theorem project_move (z : Option (V × V)) :
    (Q.edgeCounts n k).project (Q.decideSplit n k i f x y z) =
      Q.countMove n k i f x y z := by
  rcases z with _ | ⟨u,v⟩
  · rfl
  · rw [decideSplit,countMove,Decoder.project_bind,project_queryHit]
    congr 1
    funext l
    split
    · rfl
    · split <;> rfl

theorem project_round :
    (Q.edgeCounts n k).project (Q.roundScan n k i f x y) = Q.countRound n k i f x y := by
  rw [roundScan,countRound,Decoder.project_bind,project_queryHit]
  congr 1
  funext b
  cases b
  · rfl
  · simp only [↓reduceIte,splitScan,Decoder.project_bind,project_climb,
      project_retry _ _ _ _ _ _ _ _ hn,project_move,countSplit]

end PathPrinting.Forest.Search
