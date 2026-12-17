module

public import PathPrinting.ArborPolls

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open Dialogue Schedule Arbor
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)

def countClock (n k j : ℕ) : ℕ → Q.CountScan n k (Option Q.Clock)
  | 0 => .stop none
  | r+1 =>
    if hj : j ≤ Q.K then
      let i : Q.Clock := ⟨j, Nat.lt_succ_of_le hj⟩
      .ask (.inl (none, .inl (i, false))) (fun (h : Fin (n+1)) =>
        if calBitCounts n h.val then .stop (some i) else countClock n k (j+1) r)
    else .stop none

theorem project_clockScan (n k j r : ℕ) :
    (Q.edgeCounts n k).project (Q.clockScan n k j r) = Q.countClock n k j r := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih =>
    by_cases hj : j ≤ Q.K
    · simp only [clockScan, countClock, dite_eq_left hj, Decoder.project]
      apply congrArg (Dialogue.ask _)
      funext h
      change (Q.edgeCounts n k).project
        (if (h.val : ℝ) / (n : ℝ) ≤ 1/128 then .stop (some ⟨j, Nat.lt_succ_of_le hj⟩)
         else Q.clockScan n k (j+1) r) = _
      simp only [calBitCounts_eq, decide_eq_true_eq]
      split
      · rfl
      · exact ih (j+1)
    · simp only [clockScan, countClock, dite_eq_right hj, Decoder.project]

def countClimb (n k : ℕ) (i : Q.Clock) (f : Fin (rounds V)) (x y : V) :
    Q.CountScan n k Q.Scale :=
  go 0 (Q.b+2)
where
  go (s : ℕ) : ℕ → Q.CountScan n k Q.Scale
    | 0 => .stop (Fin.last (Q.b+1))
    | r+1 =>
      if hs : s ≤ Q.b+1 then
        let j : Q.Scale := ⟨s, Nat.lt_succ_of_le hs⟩
        if x = y then .stop j else
          .ask (.inl (some (f,.inl 2),.inr (i,.inr (j,false,x,y))))
            (fun (h : Fin (n+1)) =>
              if halfBitCounts n h.val then .stop j else go (s+1) r)
      else .stop (Fin.last (Q.b+1))

private theorem project_ladderScan (n k : ℕ) (i : Q.Clock) (f : Fin (rounds V)) (x y : V)
    (s r : ℕ) :
    (Q.edgeCounts n k).project (Q.ladderScan n k i f x y s r) =
      countClimb.go Q n k i f x y s r := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih =>
    by_cases hs : s ≤ Q.b+1
    · by_cases hxy : x = y
      · simp only [ladderScan, countClimb.go, dite_eq_left hs, ite_eq_left hxy, Decoder.project]
      · simp only [ladderScan, countClimb.go, dite_eq_left hs, ite_eq_right hxy, Decoder.project]
        apply congrArg (Dialogue.ask _)
        funext h
        change (Q.edgeCounts n k).project
          (if 1/2 ≤ (h.val : ℝ) / (n : ℝ) then .stop ⟨s, Nat.lt_succ_of_le hs⟩
           else Q.ladderScan n k i f x y (s+1) r) = _
        simp only [halfBitCounts_eq, Terminal.halfBit, decide_eq_true_eq]
        split
        · rfl
        · exact ih (s+1)
    · simp only [ladderScan, countClimb.go, dite_eq_right hs, Decoder.project]

theorem project_climb (n k : ℕ) (i : Q.Clock) (f : Fin (rounds V)) (x y : V) :
    (Q.edgeCounts n k).project (Q.climb n k i f x y) = Q.countClimb n k i f x y :=
  Q.project_ladderScan n k i f x y 0 (Q.b+2)

def countHit (n k : ℕ) (i : Q.Clock) (f : Fin (rounds V)) (b : Bool) (x y : V) :
    Q.CountScan n k Bool :=
  if x = y then .stop false else
    .get (Q.edgeCounts n k).menu
      (.inl (some (f,.inl (if b then 1 else 0)),.inr (i,.inl (none,x,y))))
      (fun (h : Fin (n+1)) => !senseCounts n h.val)

theorem project_queryHit (n k : ℕ) (i : Q.Clock) (f : Fin (rounds V)) (b : Bool) (x y : V) :
    (Q.edgeCounts n k).project (Q.queryHit n k i f b x y) = Q.countHit n k i f b x y := by
  by_cases hxy : x = y
  · simp only [queryHit, countHit, ite_eq_left hxy, Decoder.project]
  · simp only [queryHit, countHit, ite_eq_right hxy, Dialogue.get, Decoder.project]
    apply congrArg (Dialogue.ask _)
    funext h
    change Dialogue.stop (!decide (1/8 < (h.val : ℝ) / (n : ℝ))) = _
    rw [senseCounts_eq]

end PathPrinting.Forest.Search
