module

public import PathPrinting.ArborPolls

@[expose] public section
namespace PathPrinting.Forest.Search

open Dialogue Arbor
variable {V I : Type} {G : SimpleGraph V} (Q : Search G) (r n : ℕ) (a : I)

def countLabelClock (j : ℕ) : ℕ → Q.CountLabel r n I (Option Q.Clock)
  | 0 => .stop none
  | fuel+1 =>
    if hj : j ≤ Q.K then
      let i : Q.Clock := ⟨j, Nat.lt_succ_of_le hj⟩
      .ask (a, .inl (i, false)) fun h : Fin (n+1) =>
        if calBitCounts n h.val then .stop (some i) else countLabelClock (j+1) fuel
    else .stop none

def countRankDown (i : Q.Clock) : ℕ → ℕ → Q.CountLabel r n I (RankReply r)
  | 0, lo => .stop (if h : lo < 2^r then some ⟨lo,h⟩ else none)
  | d+1, lo =>
    if hm : lo + 2^d < 2^r then
      .ask (a,.inr (i,⟨lo + 2^d,Nat.lt_succ_of_lt hm⟩)) fun h : Fin (n+1) =>
        if senseCounts n h.val then countRankDown i d lo else countRankDown i d (lo+2^d)
    else .stop none

def countRankScan (i : Q.Clock) : Q.CountLabel r n I (RankReply r) :=
  .ask (a,.inr (i,Fin.last (2^r))) fun h : Fin (n+1) =>
    if senseCounts n h.val then countRankDown Q r n a i r 0 else .stop none

/-- The decoder's menu without constructing its real-valued interpreter. -/
abbrev countLabelMenu (I : Type) : Menu Empty where
  Index := Q.LabelSlot I r
  Answer _ := Fin (n+1)
  read _ x := x.elim
  price i := Q.slotPrice n i.2

def countLabelScan : Q.CountLabel r n I (RankReply r) :=
  Dialogue.bind (q := Q.countLabelMenu r n I) (countLabelClock Q r n a 0 (Q.K+1))
    fun z => match z with
      | none => .stop none
      | some i => countRankScan Q r n a i

def countLookupScan : Q.CountLabel r n Unit (Option ℕ) :=
  Dialogue.bind (q := Q.countLabelMenu r n Unit) (Q.countLabelScan r n ())
    fun o => .stop (unrank o)

def countLabelSlack (I : Type) : ∀ i, (Q.labelCounts I r n).Code i → ℕ
  | (_, .inl _), _ => 0
  | (_, .inr (j,b)), h =>
    if b.val = 2^r ∧ senseCounts n (h : Fin (n+1)).val = false
    then r*Q.rankUnit n j else 0

private theorem project_labelClock (j fuel : ℕ) :
    (Q.labelCounts I r n).project (Q.labelClock r n a j fuel) =
      countLabelClock Q r n a j fuel := by
  induction fuel generalizing j with
  | zero => rfl
  | succ fuel ih =>
    by_cases hj : j ≤ Q.K
    · rw [labelClock, countLabelClock, dite_eq_left hj, dite_eq_left hj, Decoder.project.eq_def]
      apply congrArg (Dialogue.ask (q := (Q.labelCounts I r n).menu) _)
      funext h
      change (Q.labelCounts I r n).project
        (if ((h : Fin (n+1)).val : ℝ) / n ≤ 1/128 then .stop (some _)
          else Q.labelClock r n a (j+1) fuel) = _
      simp only [calBitCounts_eq, decide_eq_true_eq]
      split <;> simp only [Decoder.project, ih]
    · simp only [labelClock, countLabelClock, dite_eq_right hj, Decoder.project]

private theorem project_rankDown (i : Q.Clock) (d lo : ℕ) :
    (Q.labelCounts I r n).project (Q.rankDown r n a i d lo) =
      countRankDown Q r n a i d lo := by
  induction d generalizing lo with
  | zero => rfl
  | succ d ih =>
    by_cases hm : lo + 2^d < 2^r
    · rw [rankDown, countRankDown, dite_eq_left hm, dite_eq_left hm, Decoder.project.eq_def]
      apply congrArg (Dialogue.ask (q := (Q.labelCounts I r n).menu) _)
      funext h
      change (Q.labelCounts I r n).project
        (if (1/8 : ℝ) < ((h : Fin (n+1)).val : ℝ) / n
          then Q.rankDown r n a i d lo else Q.rankDown r n a i d (lo+2^d)) = _
      simp only [senseCounts_eq, decide_eq_true_eq]
      split <;> simp only [ih]
    · simp only [rankDown, countRankDown, dite_eq_right hm, Decoder.project]

private theorem project_rankScan (i : Q.Clock) :
    (Q.labelCounts I r n).project (Q.rankScan r n a i) =
      countRankScan Q r n a i := by
  rw [rankScan, countRankScan, Decoder.project.eq_def]
  apply congrArg (Dialogue.ask (q := (Q.labelCounts I r n).menu) _)
  funext h
  change (Q.labelCounts I r n).project
    (if (1/8 : ℝ) < ((h : Fin (n+1)).val : ℝ) / n
      then Q.rankDown r n a i r 0 else .stop none) = _
  simp only [senseCounts_eq, decide_eq_true_eq]
  split <;> simp only [Decoder.project, project_rankDown]

theorem project_labelScan :
    (Q.labelCounts I r n).project (Q.labelScan r n a) = Q.countLabelScan r n a := by
  rw [labelScan, countLabelScan, Decoder.project_bind, beginLabel, project_labelClock]
  apply congrArg (Dialogue.bind (countLabelClock Q r n a 0 (Q.K+1)))
  funext z
  cases z with
  | none => rfl
  | some i => exact project_rankScan Q r n a i

theorem project_lookupScan :
    (Q.labelCounts Unit r n).project (Q.lookupScan r n) = Q.countLookupScan r n := by
  rw [lookupScan, countLookupScan, Decoder.project_bind, project_labelScan]
  rfl

theorem countLabelSlack_eq (i : (Q.labelMenu I r n).Index) (x : (Q.labelCounts I r n).Code i) :
    Q.countLabelSlack r n I i x = Q.labelSlack r n I i ((Q.labelCounts I r n).cast i x) := by
  rcases i with ⟨a, t | ⟨j,b⟩⟩
  · rfl
  · change Fin (n+1) at x
    change (if b.val = 2^r ∧ senseCounts n x.val = false then r*Q.rankUnit n j else 0) =
      (if b.val = 2^r ∧ ¬ (1/8 : ℝ) < (x.val : ℝ) / n then r*Q.rankUnit n j else 0)
    simp only [senseCounts_eq, decide_eq_false_iff_not]

end PathPrinting.Forest.Search
