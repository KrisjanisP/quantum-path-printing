module

public import PathPrinting.ArborPort
public import PathPrinting.ArborTrail

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open SimpleGraph Search

abbrev Mode (V : Type) [Fintype V] (a : ℕ) := Option (Mark (rows V a))

variable {V : Type} [Fintype V] {a : ℕ} (b : Setup V) (G : SimpleGraph V)
  (c : V → ℕ) (u : Site V a) (m : Mode V a)

def aim : Mode V a → Sym2 V → Bool
  | none => fun _ => false
  | some d => checkMark b u d

def actual : Mode V a → Sym2 V → Bool
  | none => fun _ => false
  | some d => target b G u d

abbrev small := atSite b G c u (actual b G u m)
abbrev full := spec b c u (aim b u m)

theorem aim_eq {x y : V} (h : (field b G u .unchanged).Adj x y) :
    aim b u m s(x,y) = actual b G u m s(x,y) := by
  cases m with
  | none => rfl
  | some d => exact checkMark_eq b u d (G.deleteEdges_le _ h)

def erasure {V : Type} [Fintype V] {a : ℕ} (m : Mode V a) : Flag V → Extra V a
  | some e => .skip e.val
  | none => match m with
    | none => .unchanged
    | some d => .cut d

theorem erased (e : Option (field b G u .unchanged).edgeSet) :
    field b G u (erasure m (e.map wire)) = (small b G c u m).remove e := by
  cases e with
  | some e => rfl
  | none =>
    ext x y
    have h := aim_eq b G u m (x := x) (y := y)
    rw [Search.remove,deleteEdges_adj]
    change _ ↔ (field b G u .unchanged).Adj x y ∧ actual b G u m s(x,y) ≠ true
    cases m with
    | none => simp [erasure,actual]
    | some d =>
      change ((field b G u .unchanged).deleteEdges {e | checkMark b u d e = true}).Adj x y ↔ _
      simp only [deleteEdges_adj,Set.mem_ofPred_eq]
      exact and_congr_right fun he => by rw [← h he]; rfl

def testOp : (full b c u m).Test → Micro b c a Bool
  | .inl t => issue (.pin u .unchanged u.x (none,none) t)
  | .inr (i,.inl (e,x,y)) => issue (.pin u (erasure m e) x (some y,none) (i,true))
  | .inr (i,.inr (j,h,x,y)) => issue (.pair u i j h x y)

theorem blank_goal : goal b c (none,none) = ∅ := by
  ext x
  simp [goal,TargetData.test,TargetMenu.test]

theorem only_goal (y : V) : goal b c (some y,none) = {y} := by
  ext x
  simp [goal,TargetData.test,TargetMenu.test]

theorem testOp_eq (i : (small b G c u m).Test) :
    let Q := small b G c u m
    (testOp b c u m (Q.wideTest (aim b u m) i)).serve (pay G) =
      ticket (binaryPMF (Q.mean i) (Q.mean_range i)) (Q.testSteps i) := by
  intro Q
  rcases i with t | ⟨i,⟨e,x,y⟩ | ⟨j,h,x,y⟩⟩
  · refine (issue_eq G (.pin u .unchanged u.x (none,none) t : Op b c a)).trans ?_
    simp only [observe,blank_goal]
    rfl
  · refine (issue_eq G (.pin u (erasure m (e.map wire)) x (some y,none) (i,true) :
      Op b c a)).trans ?_
    simp only [observe,only_goal]
    exact congrArg (fun F => ticket (binaryPMF
      (ComponentTest.prob (Q.one F x) Q.H {y} (i,true)) (ComponentTest.prob_range _ _ _ _))
      (Q.testSteps (.inr (i,.inl (e,x,y))))) (erased b G c u m e)
  · exact issue_eq G (.pair u i j h x y : Op b c a)

end PathPrinting.Forest.Arbor
