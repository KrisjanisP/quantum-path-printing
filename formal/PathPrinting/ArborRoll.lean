module

public import PathPrinting.ArborPayCalls

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor

open Search

variable {V A I : Type} [Fintype V] {a : ℕ} (b : Setup V) (c : V → ℕ)
  (u : Site V a) (m : Mode V a)

private theorem test_credit (t : (full b c u m).Test) :
    Credit (testOp b c u m t) 0 1 := by
  rcases t with t | ⟨i, ⟨e,x,y⟩ | ⟨j,h,x,y⟩⟩
  · exact Credit.issue (Schedule.steps_pos 11 (ComponentTest.atClock_ge t))
  · exact Credit.issue (Schedule.steps_pos 11 (ComponentTest.atClock_ge (i,true)))
  · exact Credit.issue (Schedule.steps_pos 17 (longClock_ge i))

private theorem poll_credit {n k : ℕ} (hn : 0 < n)
    (i : ((full b c u m).edgeMenu n k).Index) :
    Credit (poll b c u m n k i) 0 1 := by
  rcases i with t | ⟨j,l⟩
  · exact (test_credit b c u m t.2).ballot hn
  · exact Credit.issue (Schedule.steps_pos 17 (longClock_ge j.2.1))

private theorem search_credit (x y : V) : Credit (search b c u m x y) 0 0 := by
  unfold search searchWith
  simp only [firstScan,clockScan,Nat.zero_le,dite_true,Dialogue.bind]
  exact Credit.settled _ _ (poll_credit b c u m (trialCount_pos _ _))

private theorem label_credit (D : I → Limit V → Focus V a)
    (s : (base b c u).LabelSlot I (names V)) :
    Credit (labelOp b c u D s) 0 1 := by
  rcases s with ⟨z,t | ⟨i,j⟩⟩
  · exact Credit.issue (Schedule.steps_pos 11 (ComponentTest.atClock_ge t))
  · exact Credit.issue (Schedule.steps_pos 11 (ComponentTest.atClock_ge (i,true)))

private theorem readPlan_credit (D : I → Limit V → Focus V a) {n : ℕ}
    (hn : 0 < n) (t : (base b c u).RScan (names V) n I A) :
    Credit (readPlan b c u D t) 0 0 := by
  exact Credit.expand t _ _ fun i => (label_credit b c u D i).ballot hn

theorem lower_credit (i : Call V a) : Credit (lower b c i) 0 0 := by
  cases i with
  | scale =>
    unfold lower scaleScanOp scaleWith
    refine Credit.expand _ _ _ fun i => Credit.ballot ?_ (trialCount_pos _ _)
    exact Credit.issue (Schedule.steps_pos 10 (Schedule.tick_ge i.2.1))
  | draw =>
    change Credit (issue (.draw : Op b c a)) 0 0
    exact ⟨by change 1 ≤ 1; exact le_rfl,fun _ => Nat.zero_le _⟩
  | root T z =>
    unfold lower rootScanOp rootWith
    refine Credit.post (Credit.expand _ _ _ fun i => Credit.ballot ?_ (trialCount_pos _ _)) _
    exact Credit.issue (Schedule.steps_pos 10 (Schedule.tick_ge i.2.1))
  | edge u d x y =>
    exact (search_credit b c u (some d) x y).post _
  | estimate u =>
    exact (search_credit b c u none u.x u.x).post _
  | read u k =>
    unfold lower lookupOp lookupWith
    exact readPlan_credit b c u _ (trialCount_pos _ _) _
  | tag u x y U B =>
    unfold lower tagOp tagWith
    exact readPlan_credit b c u _ (trialCount_pos _ _) _

private theorem replace_credit (t : Script V a A) :
    Credit (t.replaceCalls (lower b c)) 0 0 := by
  induction t with
  | stop => exact le_rfl
  | ask i k ih =>
    rw [Dialogue.replaceCalls]
    exact (lower_credit b c i).bind ih

theorem driver_credit (a : ℕ) (x : StreamState V a) :
    Credit (driver b c a x) 0 0 :=
  replace_credit b c (program b a x)

theorem schedule_credit (a : ℕ) (x : StreamState V a) (m : ℕ) :
    Credit (schedule b c a x m) 1 0 :=
  (driver_credit b c a x).trim m

end PathPrinting.Forest.Arbor
