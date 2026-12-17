module

public import PathPrinting.LocalMeter

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Meter

open SimpleGraph Hash Direction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}
  (D : Meter Q r L)

def edge (i : ℕ) (K : SimpleGraph V) (x : V) (P : Sym2 V → Bool) (a b : V) :
    Paid (Option (V × V)) :=
  let _ : MeasurableSpace (Option K.edgeSet) := ⊤
  Paid.send ((D.device i K x P).firstCall D.δ a b) (fun z => z.bind Prod.snd)

def estimate (i : ℕ) (K : SimpleGraph V) (x : V) : Paid ℕ :=
  let _ : MeasurableSpace (Option K.edgeSet) := ⊤
  let A := D.device i K x (fun _ => false)
  Paid.send (A.firstCall D.δ x x) (fun z => (z.map fun a => A.upper a.1).getD 0)

def read (i : ℕ) (K : SimpleGraph V) (x : V) (a : Code r L) :=
  (D.device i K x (fun _ => false)).readCall D.δ D.f D.τ a

def tag (i : ℕ) (K : SimpleGraph V) (x u v : V) (U B : ℕ) :=
  (D.device i K x (fun _ => false)).codeCall D.δ D.f D.τ u v U B

theorem edge_cap (i : ℕ) (K : SimpleGraph V) (x : V) (P : Sym2 V → Bool) (a b : V) :
    Paid.Bound (D.edge i K x P a b) D.cap := by
  let _ : MeasurableSpace (Option K.edgeSet) := ⊤
  exact (((D.device i K x P).firstCall_cap D.δ a b).weaken (D.limits i K x P).1).send
    (fun z => z.bind Prod.snd)

theorem estimate_cap (i : ℕ) (K : SimpleGraph V) (x : V) :
    Paid.Bound (D.estimate i K x) D.cap := by
  let _ : MeasurableSpace (Option K.edgeSet) := ⊤
  simp only [estimate]
  apply Paid.Bound.send
  exact ((D.device i K x (fun _ => false)).firstCall_cap D.δ x x).weaken
    (D.limits i K x (fun _ => false)).1

theorem read_cap (i : ℕ) (K : SimpleGraph V) (x : V) (a : Code r L) :
    Paid.Bound (D.read i K x a) D.cap :=
  ((D.device i K x (fun _ => false)).readCall_cap D.δ D.f D.τ a).weaken
    (D.limits i K x _).2.1

theorem tag_cap (i : ℕ) (K : SimpleGraph V) (x u v : V) (U B : ℕ) :
    Paid.Bound (D.tag i K x u v U B) (3*L*D.cap) :=
  ((D.device i K x (fun _ => false)).codeCall_cap D.δ D.f D.τ u v U B).weaken
    (Nat.mul_le_mul_left _ (D.limits i K x _).2.2)

variable {D} {x a b : V} {i : ℕ}

theorem Ready.edge (h : D.Ready) (hx : x ∈ Q.route.support) (hi : i ≤ Q.m)
    (P : Sym2 V → Bool) (p : (Q.graph D.σ x i).Walk a b) (hp : p.IsPath)
    (ha : (Q.graph D.σ x i).Reachable x a) :
    Paid.Meets (D.edge i (Q.graph D.σ x i) x P a b) (· = scan P p) (D.unit x i) D.δ := by
  let _ : MeasurableSpace (Option (Q.graph D.σ x i).edgeSet) := ⊤
  let A := D.device i (Q.graph D.σ x i) x P
  have hg := A.firstCall_good (h.valid hx hi P) _ h.risk p hp ha
  have hcost := (h.budgets x hi P).1
  refine (hg.weaken (fun _ hz => hz) hcost le_rfl).send
    (g := fun z => z.bind Prod.snd) (R := (· = scan P p)) ?_
  rintro _ ⟨j,rfl,_⟩
  rfl

theorem Ready.estimate (h : D.Ready) (hx : x ∈ Q.route.support) (hi : i ≤ Q.m) :
    let K := Q.graph D.σ x i
    Paid.Meets (D.estimate i K x)
      (fun z => (∑ v ∈ zone K x, D.c v) ≤ z ∧ z ≤ 1024*(∑ v ∈ zone K x, D.c v))
      (D.unit x i) D.δ := by
  intro K
  let _ : MeasurableSpace (Option K.edgeSet) := ⊤
  simp only [Meter.estimate]
  have hg := (D.device i K x (fun _ => false)).firstCall_good
    (h.valid hx hi (fun _ => false)) _ h.risk
    (Walk.nil : K.Walk x x) (by simp) Reachable.rfl
  apply Paid.Meets.send (hg.weaken (fun _ hz => hz) (h.budgets x hi (fun _ => false)).1 le_rfl)
  rintro _ ⟨j,rfl,hj⟩
  exact hj

theorem Ready.read (h : D.Ready) (hx : x ∈ Q.route.support) (hi : i ≤ Q.m)
    (a : Code r L) :
    let K := Q.graph D.σ x i
    Paid.Meets (D.read i K x a) (TagLookup D.f K D.c D.τ a x) (D.unit x i) D.δ := by
  intro K
  let P := fun _ : Sym2 V => false
  exact ((D.device i K x P).readCall_good (h.valid hx hi P) _ h.risk D.f D.τ a).weaken
    (fun _ hz => hz) (h.budgets x hi P).2.1 le_rfl

theorem Ready.tag (h : D.Ready) (hx : x ∈ Q.route.support) (hi : i ≤ Q.m)
    {u : V} (hu : (Q.graph D.σ x i).Reachable x u) (v : V) (U B : ℕ) :
    let K := Q.graph D.σ x i
    Paid.Meets (D.tag i K x u v U B) (fun z => ∃ a : Fin L → Replies,
      (∀ j, GraphReplies D.f D.c K x u v (D.τ j) (widthExp r (64*U)) (a j)) ∧
      z = encode (widthExp r (64*U)) U B a) ((3*L:ℕ)*D.unit x i) D.δ := by
  intro K
  let P := fun _ : Sym2 V => false
  exact ((D.device i K x P).codeCall_good (h.valid hx hi P) _ h.risk D.f D.τ h.positions
    u v hu U B).weaken (fun _ hz => hz)
      (mul_le_mul_of_nonneg_left (h.budgets x hi P).2.2 (by positivity)) le_rfl

end PathPrinting.Forest.CutPlan.Meter
