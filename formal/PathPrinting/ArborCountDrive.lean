module

public import PathPrinting.ArborCountRetry

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search
open Dialogue
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G) (n k : ℕ)

def countDrive (i : Q.Clock) : ℕ → V → V → Q.CountScan n k (Option (V × V))
  | 0, _, _ => .stop none
  | l+1, x, y =>
    if h : l < rounds V then
      (Q.countRound n k i ⟨l,h⟩ x y).bind fun z =>
        match z with
        | none => .stop none
        | some (true,u,v) => .stop (some (u,v))
        | some (false,u,v) => countDrive i l u v
    else .stop none

def countFirst (x y : V) : Q.CountScan n k Q.ScanResult :=
  (Q.countClock n k 0 (Q.K+1)).bind fun o => match o with
    | none => .stop none
    | some i => (Q.countDrive n k i (rounds V) x y).bind fun z => .stop (some (i,z))

theorem project_drive (i : Q.Clock) (l : ℕ) (x y : V) (hn : 0 < n) :
    (Q.edgeCounts n k).project (Q.driveScan n k i l x y) = Q.countDrive n k i l x y := by
  induction l generalizing x y with
  | zero => rfl
  | succ l ih =>
    rw [driveScan,countDrive]
    split
    · rw [Decoder.project_bind,project_round _ _ _ _ _ _ _ hn]
      congr 1
      funext o
      rcases o with _|⟨_|_,u,v⟩
      · rfl
      · exact ih u v
      · rfl
    · rfl

theorem project_first (x y : V) (hn : 0 < n) :
    (Q.edgeCounts n k).project (Q.firstScan n k x y) = Q.countFirst n k x y := by
  rw [firstScan,countFirst,Decoder.project_bind,project_clockScan]
  congr 1
  funext o
  cases o with
  | none => rfl
  | some i =>
    rw [afterClock,Decoder.project_bind,project_drive _ _ _ _ _ _ _ hn]
    rfl

end PathPrinting.Forest.Search

namespace PathPrinting.Forest.Arbor
open Dialogue Search
variable {V : Type} [Fintype V] {a : ℕ} (b : Setup V) (c : V → ℕ)
  (u : Site V a) (m : Mode V a)

def countPoll (n k : ℕ) : ∀ i, Micro b c a (((full b c u m).edgeCounts n k).Code i)
  | .inl t => (testOp b c u m t.2).votes n
  | .inr (j,_) => issue (.flag u j.2)

def countSearch (x y : V) : Micro b c a (full b c u m).ScanResult :=
  let Q := full b c u m
  let N := Fintype.card V
  let n := edgeCount N Q.K Q.b (N^(a+128))
  let k := freshCount N Q.K Q.b (N^(a+128))
  (Q.countFirst n k x y).settle reserve (countPoll b c u m n k) (Q.answerPrice n k) 0

/-- This is equality before the oracle, trimming and sampling. The public
repetition count is positive, as needed for a diagonal length of zero. -/
theorem countSearch_eq (x y : V) : countSearch b c u m x y = search b c u m x y := by
  let Q := full b c u m
  let N := Fintype.card V
  let n := edgeCount N Q.K Q.b (N^(a+128))
  let k := freshCount N Q.K Q.b (N^(a+128))
  have hr (i) : (countPoll b c u m n k i).post ((Q.edgeCounts n k).cast i) = poll b c u m n k i := by
    rcases i with t|⟨j,l⟩
    · exact votes_eq _ n
    · rfl
  have he := (Q.edgeCounts n k).project_settle reserve _ _ hr
    (Q.answerPrice n k) (Q.firstScan n k x y) 0
  have hn : 0 < n := trialCount_pos _ _
  rw [Q.project_first n k x y hn] at he
  exact he

end PathPrinting.Forest.Arbor
