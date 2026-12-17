module

public import PathPrinting.ArborFirstPocket
public import PathPrinting.ArborFirstStep

@[expose] public section
namespace PathPrinting.Forest.Arbor
open Dialogue Search

section
variable {V : Type} [Fintype V] {a : ℕ} (b : Setup V) (c : V → ℕ)
  (u : Site V a) (m : Mode V a) (n k : ℕ)

def testStep : (full b c u m).Test → ConsoleStep b c a Bool (Option Bool)
  | .inl t => issueStep b c (.pin u .unchanged u.x (none,none) t)
  | .inr (i,.inl (e,x,y)) => issueStep b c (.pin u (erasure m e) x (some y,none) (i,true))
  | .inr (i,.inr (j,h,x,y)) => issueStep b c (.pair u i j h x y)

theorem testStep_realizes (t : (full b c u m).Test) :
    (testStep b c u m t).Realizes (testOp b c u m t) := by
  rcases t with _|⟨_,⟨_,_,_⟩|⟨_,_,_,_⟩⟩ <;> exact issueStep_realizes b c _

theorem countPoll_starts (hn : 0 < n) (i : (full b c u m).Address n k) :
    Starts (countPoll b c u m n k i) := by
  rcases i with t|⟨_,_⟩
  · rw [countPoll]
    apply Starts.votes _ hn
    rcases t.2 with _|⟨_,⟨_,_,_⟩|⟨_,_,_,_⟩⟩ <;> trivial
  · trivial

/-- A poll retains a pair of finite counters or the flag just returned.
The branch is recovered from the calling token, not another register. -/
def pollStep : ∀ i, ConsoleStep b c a (((full b c u m).edgeCounts n k).Code i) (PollToken V n)
  | .inl t =>
    ((testStep b c u m t.2).votes n).store (fun z => (z,none)) Prod.fst
  | .inr (j,_) =>
    (issueStep b c (.flag u j.2)).store (fun z => ((0,0,none),z)) Prod.snd

theorem pollStep_realizes (i : (full b c u m).Address n k) :
    (pollStep b c u m n k i).Realizes (countPoll b c u m n k i) := by
  rcases i with t|⟨j,f⟩
  · exact ((testStep_realizes b c u m t.2).votes n).store (fun _ => rfl)
  · exact (issueStep_realizes b c (.flag u j.2)).store (fun _ => rfl)

end

variable {N a : ℕ} (b : Setup (Fin N)) (c : Fin N → ℕ) (u : Site (Fin N) a)
  (m : Mode (Fin N) a) (n k : ℕ) (Q : Search (⊤ : SimpleGraph (Fin N))) (h : Q = full b c u m)
  (x y : Fin N) (d : ℕ)

def searchStep : ConsoleStep b c a Q.ScanResult (Q.SearchToken n k d) :=
  let f : ∀ i, ConsoleStep b c a ((Q.countStepMenu n k).Answer i) (PollToken (Fin N) n) :=
    h.symm ▸ pollStep b c u m n k
  Stepper.settle (q := Q.countStepMenu n k) (r := runPanel b c a)
    Op.reserve (2^(400*d)) (Q.answerPrice n k) (Q.firstStepper n k x y) f

theorem searchStep_realizes (hn : 0 < n)
    (hb : ∀ z, (full b c u m).answerPrice n k z ≤ 2^(400*d)) :
    (searchStep b c u m n k (full b c u m) rfl x y d).Realizes
      (((full b c u m).countFirst n k x y).settle reserve
        (countPoll b c u m n k) ((full b c u m).answerPrice n k) 0) :=
  ((full b c u m).firstStepper_realizes n k x y).settle
    (q := (full b c u m).countStepMenu n k) (r := runPanel b c a)
    (f := pollStep b c u m n k) (read := countPoll b c u m n k)
    Op.reserve (2^(400*d)) ((full b c u m).answerPrice n k)
    (pollStep_realizes b c u m n k) (countPoll_starts b c u m n k hn) hb

end PathPrinting.Forest.Arbor
