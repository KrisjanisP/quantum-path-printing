module

public import PathPrinting.ArborPolls

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open Dialogue
open scoped Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G) (n k : ℕ)
  (p : Phase V k) (i : Q.Clock) (j : Q.Scale) (x y : V)

def countSense (z : Option G.edgeSet) : Q.CountScan n k Bool :=
  .get (Q.edgeCounts n k).menu (.inl (p,.inr (i,.inl (z,x,y))))
    (fun h : Fin (n+1) => Arbor.senseCounts n h.val)

theorem project_sense (z : Option G.edgeSet) :
    (Q.edgeCounts n k).project (Q.sense n k p i z x y) = Q.countSense n k p i x y z := by
  simp only [sense,countSense,Dialogue.get,Decoder.project]
  congr 1
  funext h
  rw [Arbor.senseCounts_eq]
  rfl

def countOrient (z : G.edgeSet) : Q.CountScan n k (Option (V × V)) :=
  (Q.countSense n k p i x y (some z)).bind fun b =>
    if b then .stop none else
    let a := (net G).tail z
    let c := (net G).head z
    if y = a then .stop (some (c,a)) else
      .get (Q.edgeCounts n k).menu (.inl (p,.inr (i,.inl (some z,x,a))))
        (fun h : Fin (n+1) => if Arbor.senseCounts n h.val then some (a,c) else some (c,a))

theorem project_orient (z : G.edgeSet) :
    (Q.edgeCounts n k).project (Q.orientScan n k p i x y z) =
      Q.countOrient n k p i x y z := by
  rw [orientScan,countOrient,Decoder.project_bind,project_sense]
  apply congrArg (Dialogue.bind (Q.countSense n k p i x y (some z)))
  funext b
  cases b
  · by_cases hy : y = (net G).tail z
    · simp [hy,Decoder.project]
    · simp only [Bool.false_eq_true,ite_false,hy,Dialogue.get,Decoder.project]
      congr 1
      funext h
      simp only [Arbor.senseCounts_eq,decide_eq_true_eq]
      rfl
  · rfl

/-- Use the full count for a diagonal length, with no read. -/
def countLength : Q.CountScan n k (Fin (n+1)) :=
  if x = y then .stop (Fin.last n) else
    .get (Q.edgeCounts n k).menu (.inl (p,.inr (i,.inr (j,true,x,y)))) id

theorem project_lengthRead (hn : 0 < n) :
    (Q.edgeCounts n k).project (Q.lengthRead n k p i j x y) =
      (Q.countLength n k p i j x y).post (fun h => Q.lengthValue j ((h.val:ℝ)/n)) := by
  by_cases h : x = y
  · have hnR : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
    simp [lengthRead,countLength,h,Decoder.project,Dialogue.post,Dialogue.bind,hnR]
  · simp only [lengthRead,countLength,h,ite_false]
    rfl

private theorem project_lengthReuse (hn : 0 < n) (P : Prop) [Decidable P]
    (total : Fin (n+1)) :
    (Q.edgeCounts n k).project
      (if P then .stop (Q.lengthValue j ((total.val:ℝ)/n)) else Q.lengthRead n k p i j x y) =
      (if P then .stop total else Q.countLength n k p i j x y).post
        (fun h => Q.lengthValue j ((h.val:ℝ)/n)) := by
  by_cases h : P
  · simp [h,Decoder.project,Dialogue.post,Dialogue.bind]
  · simpa only [h,ite_false] using Q.project_lengthRead n k p i j x y hn

/-- Reuse the baseline tally when a side has the same address. -/
def countJudge (u v : V) : Q.CountScan n k (Option (V × V)) :=
  (Q.countLength n k p i j x y).bind fun total =>
    (if u = y then .stop total else Q.countLength n k p i j x u).bind fun left =>
      (if v = x then .stop total else Q.countLength n k p i j v y).bind fun right =>
        .stop (if Arbor.lengthCompareCounts n left.val total.val &&
          Arbor.lengthCompareCounts n right.val total.val then some (u,v) else none)

theorem project_judge (hn : 0 < n) (u v : V) :
    (Q.edgeCounts n k).project (Q.judgeScan n k p i j x y u v) =
      Q.countJudge n k p i j x y u v := by
  rw [judgeScan,countJudge,Decoder.project_bind,project_lengthRead Q n k p i j x y hn,bind_post]
  apply congrArg (Dialogue.bind (Q.countLength n k p i j x y))
  funext total
  rw [Decoder.project_bind,project_lengthReuse Q n k p i j x u hn (u = y) total,bind_post]
  apply congrArg (Dialogue.bind (if u = y then .stop total else Q.countLength n k p i j x u))
  funext left
  rw [Decoder.project_bind,project_lengthReuse Q n k p i j v y hn (v = x) total,bind_post]
  apply congrArg (Dialogue.bind (if v = x then .stop total else Q.countLength n k p i j v y))
  funext right
  rw [Arbor.lengthCompareCounts_eq Q n left.val total.val
      (Nat.le_of_lt_succ left.isLt) (Nat.le_of_lt_succ total.isLt) j,
    Arbor.lengthCompareCounts_eq Q n right.val total.val
      (Nat.le_of_lt_succ right.isLt) (Nat.le_of_lt_succ total.isLt) j]
  simp [Decoder.project]

def countAttempt : Option G.edgeSet → Q.CountScan n k (Option (V × V))
  | none => .stop none
  | some z => (Q.countOrient n k p i x y z).bind fun o =>
      match o with
      | none => .stop none
      | some (u,v) => Q.countJudge n k p i j x y u v

theorem project_attempt (d : Option G.edgeSet) (hn : 0 < n) :
    (Q.edgeCounts n k).project (Q.attemptScan n k p i j x y d) =
      Q.countAttempt n k p i j x y d := by
  cases d with
  | none => rfl
  | some z =>
    rw [attemptScan,countAttempt,Decoder.project_bind,project_orient]
    apply congrArg (Dialogue.bind (Q.countOrient n k p i x y z))
    funext o
    rcases o with _|⟨u,v⟩
    · rfl
    · exact Q.project_judge n k p i j x y hn u v

end PathPrinting.Forest.Search
