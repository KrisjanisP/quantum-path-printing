module

public import PathPrinting.ArborCascade
public import PathPrinting.ArborCountLabel

@[expose] public section
namespace PathPrinting.Forest.Search

open Dialogue Arbor

variable {V I : Type} {G : SimpleGraph V} (Q : Search G) (r n : ℕ) (a : I)

/-- The last clock index is the exhausted sentinel. A pass returns the
current clock without issuing another question. -/
abbrev CountLabelClockState := Fin (Q.K+2) × Bool

def countLabelClockStepper :
    Stepper (Q.countLabelMenu r n I) (Option Q.Clock) Q.CountLabelClockState :=
  ⟨(0,false),fun (j,passed) =>
    if hj : j.val ≤ Q.K then
      let i : Q.Clock := ⟨j.val,Nat.lt_succ_of_le hj⟩
      if passed then .halt (some i) else
        .ask (a,.inl (i,false)) fun h =>
          if calBitCounts n h.val then (j,true)
          else (⟨j.val+1,by omega⟩,false)
    else .halt none⟩

private theorem countLabelClock_tracks (j : Fin (Q.K+2)) (fuel : ℕ)
    (he : j.val+fuel = Q.K+1) :
    Tracks (Q.countLabelClockStepper r n a).step (j,false)
      (Q.countLabelClock r n a j.val fuel) := by
  induction fuel generalizing j with
  | zero =>
    have hj : ¬ j.val ≤ Q.K := by omega
    rw [countLabelClock]
    exact .halt (by simp [countLabelClockStepper,hj])
  | succ fuel ih =>
    have hj : j.val ≤ Q.K := by omega
    let j' : Fin (Q.K+2) := ⟨j.val+1,by omega⟩
    rw [countLabelClock,dite_eq_left hj]
    refine .ask (next := fun h => if calBitCounts n h.val then (j,true) else (j',false))
      (by simp [countLabelClockStepper,hj,j']) ?_
    intro h
    by_cases hp : calBitCounts n h.val
    · simp only [ite_eq_left hp]
      exact .halt (by simp [countLabelClockStepper,hj])
    · simp only [ite_eq_right hp]
      exact ih j' (by dsimp [j']; omega)

theorem countLabelClockStepper_realizes :
    (Q.countLabelClockStepper r n a).Realizes (Q.countLabelClock r n a 0 (Q.K+1)) :=
  countLabelClock_tracks Q r n a 0 (Q.K+1) (by simp)

/-- `none` is entry, `some none` is a failed entry query, and
`some (some (d,lo))` is the residual binary descent. -/
abbrev CountRankState (r : ℕ) := Option (Option (Fin (r+1) × Fin (2^r)))

def countRankScanStepper (i : Q.Clock) :
    Stepper (Q.countLabelMenu r n I) (RankReply r) (CountRankState r) :=
  ⟨none,fun z => match z with
    | none => .ask (a,.inr (i,Fin.last (2^r))) fun h =>
        some (if senseCounts n h.val then
          some (Fin.last r,⟨0,Nat.pow_pos (by decide)⟩) else none)
    | some none => .halt none
    | some (some (d,lo)) =>
      if d.val = 0 then .halt (some lo) else
        let d' : Fin (r+1) := ⟨d.val-1,(Nat.sub_le _ _).trans_lt d.isLt⟩
        if hm : lo.val+2^d'.val < 2^r then
          .ask (a,.inr (i,⟨lo.val+2^d'.val,Nat.lt_succ_of_lt hm⟩)) fun h =>
            some (some (d',if senseCounts n h.val then lo else ⟨lo.val+2^d'.val,hm⟩))
        else .halt none⟩

private theorem countRankDown_tracks (i : Q.Clock) (d : ℕ) (hd : d ≤ r)
    (lo : Fin (2^r)) :
    Tracks (Q.countRankScanStepper r n a i).step
      (some (some (⟨d,Nat.lt_succ_of_le hd⟩,lo)))
      (Q.countRankDown r n a i d lo.val) := by
  induction d generalizing lo with
  | zero =>
    rw [countRankDown,dite_eq_left lo.isLt]
    exact .halt rfl
  | succ d ih =>
    have hd' : d ≤ r := by omega
    by_cases hm : lo.val+2^d < 2^r
    · rw [countRankDown,dite_eq_left hm]
      refine .ask (next := fun h => some (some (⟨d,Nat.lt_succ_of_le hd'⟩,
        if senseCounts n h.val then lo else ⟨lo.val+2^d,hm⟩))) ?_ ?_
      · simp only [countRankScanStepper,Fin.val_mk,Nat.succ_ne_zero,ite_false,
          Nat.succ_sub_one,dite_eq_left hm]
      · intro h
        by_cases hp : senseCounts n h.val
        · simp only [ite_eq_left hp]
          exact ih hd' lo
        · simp only [ite_eq_right hp]
          exact ih hd' ⟨lo.val+2^d,hm⟩
    · rw [countRankDown,dite_eq_right hm]
      exact .halt (by simp only [countRankScanStepper,Fin.val_mk,Nat.succ_ne_zero,ite_false,
        Nat.succ_sub_one,dite_eq_right hm])

theorem countRankScanStepper_realizes (i : Q.Clock) :
    (Q.countRankScanStepper r n a i).Realizes (Q.countRankScan r n a i) := by
  rw [countRankScan]
  refine .ask (next := fun h => some (if senseCounts n h.val then
    some (Fin.last r,⟨0,Nat.pow_pos (by decide)⟩) else none)) rfl ?_
  intro h
  by_cases hp : senseCounts n h.val
  · simp only [ite_eq_left hp]
    exact countRankDown_tracks Q r n a i r le_rfl ⟨0,Nat.pow_pos (by decide)⟩
  · simp only [ite_eq_right hp]
    exact .halt rfl

abbrev CountLabelScanState := Q.CountLabelClockState × Option (CountRankState r)

def countLabelScanStepper :
    Stepper (Q.countLabelMenu r n I) (RankReply r) (Q.CountLabelScanState r) :=
  (Q.countLabelClockStepper r n a).bind fun z => match z with
    | none => Stepper.done (some none) none
    | some i => Q.countRankScanStepper r n a i

theorem countLabelScanStepper_realizes :
    (Q.countLabelScanStepper r n a).Realizes (Q.countLabelScan r n a) := by
  rw [countLabelScanStepper,countLabelScan]
  refine (Q.countLabelClockStepper_realizes r n a).bind ?_
  intro z
  cases z with
  | none => exact Stepper.done_realizes (some none) none
  | some i => exact Q.countRankScanStepper_realizes r n a i

def countLookupScanStepper :
    Stepper (Q.countLabelMenu r n Unit) (Option ℕ) (Q.CountLabelScanState r) :=
  (Q.countLabelScanStepper r n ()).map Search.unrank

theorem countLookupScanStepper_realizes :
    (Q.countLookupScanStepper r n).Realizes (Q.countLookupScan r n) :=
  (Q.countLabelScanStepper_realizes r n ()).map Search.unrank

end PathPrinting.Forest.Search
