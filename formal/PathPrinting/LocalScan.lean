module

public import PathPrinting.SingleCall
public import PathPrinting.PaidPrepare
public import PathPrinting.RouteOrder

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Meter

open SimpleGraph Hash Direction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}
  (D : Meter Q r L)

/-- Reference outputs for the deterministic parts of a transition.
They are not supplied to any measurement. -/
def reference := Answers.ideal D.f D.c D.τ
def spec := D.reference.calls D.σ D.f

def prepare (s : Stack r L) (A : Q.Stamps) (x y : V) :=
  let i := s.length
  let K := Q.filterAt D.σ A i
  Q.prepCall x y i A
    (fun j => D.edge i K x (Q.singleHit D.σ (i+1) j))
    (fun a => D.edge i K x (Q.combinedHit D.σ (i+1) a))

def cross (s : Stack r L) (A : Q.Stamps) (x y : V) :=
  let i := s.length
  D.edge i (Q.filterAt D.σ A i) x (Q.combinedHit D.σ (i+1) (Q.marked A (i+1))) x y

theorem prepare_cap (s : Stack r L) (A : Q.Stamps) (x y : V) :
    Paid.Bound (D.prepare s A x y) (Q.scanLimit*D.cap) := by
  simp only [prepare]
  apply Q.prepCall_cap
  · intro j; exact D.edge_cap _ _ _ _
  · intro a; exact D.edge_cap _ _ _ _

theorem cross_cap (s : Stack r L) (A : Q.Stamps) (x y : V) :
    Paid.Bound (D.cross s A x y) D.cap := by
  simp only [cross]
  exact D.edge_cap _ _ _ _ _ _

variable {D} {x y : V} {s : Stack r L} {i k : ℕ}

theorem Ready.correct (h : D.Ready) : D.reference.Correct D.σ D.f D.c D.τ :=
  Answers.ideal_correct h.sound.valid _ _ _ _

theorem Ready.reaches (h : D.Ready) (hx : x ∈ Q.route.support) (hi : s.length ≤ Q.m)
    (hs : Held D.σ D.f D.c D.τ x s) (hk : s.length ≤ k) :
    (Q.graph D.σ x s.length).Reachable x (D.spec.finish s (Q.stamps D.σ x k) x) := by
  obtain ⟨p,hp⟩ := Answers.route_target h.sound.valid hx
  rw [spec,Calls.finish,h.correct.boundary h.sound.valid h.sound.root hi hx hs hk p hp]
  cases he : scan (outside (Q.graph D.σ x s.length)) p with
  | none => exact (scan_inside h.sound.valid.forest (G.deleteEdges_le _) p hp).mp he
  | some e =>
    rcases e with ⟨u,v⟩
    exact (exit_of_scan h.sound.valid.forest (G.deleteEdges_le _) p hp he).near

/-- The starting point of the next search stays in the same component
on the first correct branch. No simultaneous all-adaptive-queries event
is used. -/
theorem Ready.count (h : D.Ready) (hx : x ∈ Q.route.support) (hi : i ≤ Q.m)
    (hy : (Q.graph D.σ x i).Reachable x y) (P : Sym2 V → Bool) (n : ℕ) :
    let K := Q.graph D.σ x i
    let next := D.reference.first i K P
    Paid.Meets (countCall (D.edge i K x P) y n x) (· = meteredCount next y n x)
      ((meteredCount next y n x).2 * D.unit x i) (n*D.δ) := by
  classical
  intro K next
  apply countCall_good h.risk.le (fun a => K.Reachable x a) _ _ _ Reachable.rfl
  · intro a ha
    have hab := ha.symm.trans hy
    have he : next a y = scan P (Classical.choice hab).bypass := by
      simp only [next,reference,Answers.ideal,dite_eq_left hab]
    rw [he]
    exact h.edge hx hi _ _ (Classical.choice hab).bypass_isPath ha
  · intro a u v ha hv
    have hab := ha.symm.trans hy
    simp only [next,reference,Answers.ideal,dite_eq_left hab] at hv
    have hm := (Classical.choice hab).bypass.snd_mem_support_of_mem_edges (scan_mem P _ hv)
    exact ha.trans (Walk.reachable_of_mem_support (Classical.choice hab).bypass.start_mem_support hm)

theorem Ready.prepare (h : D.Ready) (hx : x ∈ Q.route.support) (hi : s.length ≤ Q.m)
    (hs : Held D.σ D.f D.c D.τ x s) :
    let A := Q.stamps D.σ x s.length
    Paid.Meets (D.prepare s A x (D.spec.finish s A x)) (· = D.spec.prepare s A x)
      (D.spec.scansUsed s A x * D.unit x s.length) (Q.scanLimit*D.δ) := by
  intro A
  have hr := h.reaches hx hi hs le_rfl
  simp only [Meter.prepare,Calls.prepare,Calls.scansUsed]
  apply Q.prepCall_good _ _ _ _ _ _ _ _ h.risk.le
  · intro j n
    simp only [spec,Answers.calls,A,Q.filterAt_eq D.σ x le_rfl]
    exact h.count hx hi hr _ n
  · intro a n
    simp only [spec,Answers.calls,A,Q.filterAt_eq D.σ x le_rfl]
    exact h.count hx hi hr _ n

theorem Ready.cross (h : D.Ready) (hx : x ∈ Q.route.support) (hi : s.length ≤ Q.m)
    (hs : Held D.σ D.f D.c D.τ x s) (hk : s.length ≤ k) :
    let A := Q.stamps D.σ x k
    Paid.Meets (D.cross s A x (D.spec.finish s A x)) (· = D.spec.cross s A x)
      (D.unit x s.length) D.δ := by
  classical
  intro A
  obtain ⟨p⟩ := h.reaches hx hi hs hk
  let P := Q.combinedHit D.σ (s.length+1) (Q.marked A (s.length+1))
  have he : D.spec.cross s A x = scan P p.bypass := by
    change D.reference.first s.length (Q.filterAt D.σ A s.length) P x
      (D.spec.finish s A x) = _
    rw [show Q.filterAt D.σ A s.length = _ from Q.filterAt_eq D.σ x hk]
    exact h.correct.scan s.length hi x hx _ p.bypass p.bypass_isPath
  rw [he]
  simp only [Meter.cross,A,Q.filterAt_eq D.σ x hk]
  exact h.edge hx hi P p.bypass p.bypass_isPath Reachable.rfl

end PathPrinting.Forest.CutPlan.Meter
