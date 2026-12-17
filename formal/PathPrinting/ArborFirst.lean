module

public import PathPrinting.ArborWire
public import PathPrinting.ArborNumerals

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open SimpleGraph Search

variable {V : Type} [Fintype V] {a : ℕ} (b : Setup V) (G : SimpleGraph V)
  (c : V → ℕ) (u : Site V a) (m : Mode V a)

def poll (n k : ℕ) : ∀ i, Micro b c a (((full b c u m).edgeMenu n k).Answer i)
  | .inl t => (testOp b c u m t.2).ballot n
  | .inr (j,_) => issue (.flag u j.2)

theorem poll_eq (n k : ℕ) (i : (small b G c u m).Address n k) :
    let Q := small b G c u m
    let e := Q.widen (aim b u m) n k
    (poll b c u m n k (e.addr i)).serve (pay G) =
      (ticket (Q.drawLaw n k i) ((Q.edgeMenu n k).price i)).send (e.cast i) := by
  intro Q e
  rcases i with ⟨p,t⟩ | ⟨j,l⟩
  · refine (Dialogue.serve_ballot (q := panel b c a) (pay G)
      (testOp b c u m (Q.wideTest (aim b u m) t)) n (p := Q.mean t)
      (hp := Q.mean_range t) (w := Q.testSteps t) (testOp_eq b G c u m t)).trans ?_
    exact (Paid.send_id _).symm
  · refine (issue_eq G (.flag u j.2 : Op b c a)).trans ?_
    simp only [observe,ticket,Paid.send,PMF.map_comp,Function.comp_def]
    rfl

def searchWith (n k : ℕ) (x y : V) : Micro b c a (full b c u m).ScanResult :=
  let Q := full b c u m
  (Q.firstScan n k x y).settle reserve (poll b c u m n k) (Q.answerPrice n k) 0

def search (x y : V) : Micro b c a (full b c u m).ScanResult :=
  let Q := full b c u m
  let N := Fintype.card V
  let n := edgeCount N Q.K Q.b (N^(a+128))
  let k := freshCount N Q.K Q.b (N^(a+128))
  searchWith b c u m n k x y

/-- Every attempt, including failed attempts after misleading estimates,
has the original adaptive first-call law with its original debit. -/
theorem search_eq (x y : V) :
    let _ : MeasurableSpace (Option (field b G u .unchanged).edgeSet) := ⊤
    (search b c u m x y).serve (pay G) =
      (small b G c u m).firstCall (gauge b c u.T u.z).δ x y := by
  intro inst
  let Q := small b G c u m
  let δ := (gauge b c u.T u.z).δ
  let n := Q.scanTrials δ
  let k := Q.freshDraws δ
  have h := Q.wider_first (aim b u m) n k x y (fun he => aim_eq b G u m he)
  simp only [search,edge_count (full b c u m),fresh_count (full b c u m)]
  refine Eq.trans ?_ (Q.directFirst_law δ x y)
  exact h.settled (u := panel b c a) (pay G) reserve (poll b c u m n k)
    (Q.drawLaw n k) (Q.draw_allowed n k) (reserve_eq G) (poll_eq b G c u m n k)
    (Q.answerPrice n k) 0

def edgeOp (d : Mark (rows V a)) (x y : V) : Micro b c a (Option (V × V)) :=
  (search b c u (some d) x y).post (fun z => z.bind Prod.snd)

def estimateOp : Micro b c a ℕ :=
  (search b c u none u.x u.x).post fun z =>
    (z.map fun a => (base b c u).upper a.1).getD 0

theorem edgeOp_eq (d : Mark (rows V a)) (x y : V) :
    (edgeOp b c u d x y).serve (pay G) = respond b G c (.edge u d x y) := by
  rw [edgeOp,Dialogue.serve_post,search_eq]
  rfl

theorem estimateOp_eq :
    (estimateOp b c u).serve (pay G) = respond b G c (.estimate u) := by
  rw [estimateOp,Dialogue.serve_post,search_eq]
  rfl

end PathPrinting.Forest.Arbor
