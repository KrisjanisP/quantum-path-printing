module

public import PathPrinting.ArborMicroProbe
public import PathPrinting.ArborMicroLabel
public import PathPrinting.ArborPollStep
public import PathPrinting.ArborCountPlug

@[expose] public section
namespace PathPrinting.Forest.Arbor
open Dialogue Search Terminal

set_option autoImplicit false

private theorem countSearch_starts {V : Type} [Fintype V] {a : ℕ}
    (b : Setup V) (c : V → ℕ) (u : Site V a) (m : Mode V a) (x y : V) :
    Starts (countSearch b c u m x y) := by
  let Q := full b c u m
  let N := Fintype.card V
  let n := edgeCount N Q.K Q.b (N^(a+128))
  let k := freshCount N Q.K Q.b (N^(a+128))
  exact starts_settle (r := panel b c a) (Q.countFirst n k x y)
    Op.reserve (countPoll b c u m n k) (Q.answerPrice n k) 0

theorem countLower_starts {V : Type} [Fintype V] {a : ℕ} (b : Setup V) (c : V → ℕ)
    (i : Call V a) : Dialogue.Starts (countLower b c i) := by
  cases i with
  | scale =>
    rw [countLower,countScaleWith]
    apply Starts.expand (r := panel b c a) (w := Op.reserve)
    simp only [countScaleScan,List.finRange_succ,through,countReadAt,countCalBit,
      Dialogue.get,Dialogue.bind,Starts]
  | draw => trivial
  | root T z =>
    rw [countLower,countRootWith]
    apply Starts.post
    apply Starts.expand (r := panel b c a) (w := Op.reserve)
    simp only [countRootScan,countReadAt,List.finRange_succ,through,countCalBit,
      Dialogue.get,Dialogue.bind,Starts]
  | edge u m x y =>
    exact (countSearch_starts b c u (some m) x y).post _
  | estimate u =>
    exact (countSearch_starts b c u none u.x u.x).post _
  | read u v =>
    rw [countLower,countLookup,countPlan]
    apply Starts.expand (r := panel b c a) (w := Op.reserve)
    trivial
  | tag u x y U B =>
    have ht : 0 < tags V a := by
      unfold tags SeedWalk.trials
      exact Nat.zero_lt_succ _
    rw [countLower,countTag,countPlan]
    apply Starts.expand (r := panel b c a) (w := Op.reserve)
    unfold countCode
    cases h : List.finRange (tags V a) with
    | nil =>
      have hn := congrArg List.length h
      simp only [List.length_finRange,List.length_nil] at hn
      omega
    | cons p ps =>
      rw [countList,countPosition,countLabelScan,countLabelClock,dite_eq_left (Nat.zero_le _)]
      trivial

end PathPrinting.Forest.Arbor
