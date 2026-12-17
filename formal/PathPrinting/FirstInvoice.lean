module

public import PathPrinting.FiniteTrial
public import PathPrinting.Invoice
public import PathPrinting.Paid
public import PathPrinting.Prepare

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Search

open SimpleGraph MeasureTheory Confidence Schedule
open scoped PathPrinting.GraphFlow Classical
variable {V A : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G)
  [MeasurableSpace (Option G.edgeSet)] [MeasurableSingletonClass (Option G.edgeSet)]
  {k n : ℕ}

set_option synthInstance.maxSize 512

def takeQuery (n k : ℕ) (u : (Q.FreshTest k → ℕ → Bool) × Q.Samples) :=
  (takeSlots n u.1,takeSlots k u.2)

omit [MeasurableSingletonClass (Option G.edgeSet)] in
theorem measurable_takeQuery (n k : ℕ) : Measurable (Q.takeQuery n k) :=
  ((measurable_takeSlots _).comp measurable_fst).prodMk
    ((measurable_takeSlots _).comp measurable_snd)

/-- Take the finite prefix of each proof-side stream. Only the decision
tree's tested cells and draws are billed. -/
def queryLaw (n k : ℕ) (g : Q.Computation k A) : PMF A :=
  finiteLaw (Q.freshLaw k) (Q.measurable_takeQuery n k) fun a =>
    g (estimate n (padSlots false a.1)) (padSlots none a.2)

variable {Q}

theorem Strategy.event {g : Q.Computation k A} {d : Q.Computation k ℕ}
    (h : Q.Strategy n k g d) (P : A → Prop) :
    miss (Q.queryLaw n k g) P =
      (Q.freshLaw k).real {u | ¬ P (g (estimate n u.1) u.2)} := by
  unfold miss queryLaw
  rw [finiteLaw_event]
  unfold Measure.real
  congr 2
  ext u
  simp only [Set.mem_ofPred_eq,takeQuery,estimate_pad]
  rw [h.samples Q _ (ω := padSlots none (takeSlots k u.2)) (ω' := u.2)
    (fun r t ht => by simp [padSlots,takeSlots,ht])]

variable (Q)

/-- Use n² potential edges in the test count. A caller need not determine
the edge count of the current filtered graph. -/
def testLimit (k : ℕ) :=
  let n := Fintype.card V
  Fintype.card (Phase V k) * ((Q.K+1)*(2 + (n^2 + 1 + 2*(Q.b+2))*n^2))

omit [MeasurableSpace (Option G.edgeSet)] [MeasurableSingletonClass (Option G.edgeSet)] in
theorem testLimit_le (k : ℕ) : Fintype.card (Q.FreshTest k) ≤ Q.testLimit k := by
  obtain ⟨E,hE⟩ := GraphFlow.exists_orientation G
  have hinj : Function.Injective (fun e => (E.tail e,E.head e)) := by
    intro x y he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    exact Subtype.ext (by rw [← hE x,← hE y,h₁,h₂])
  have he : Fintype.card G.edgeSet ≤ (Fintype.card V)^2 := by
    simpa [sq] using Fintype.card_le_of_injective _ hinj
  unfold testLimit FreshTest
  rw [Fintype.card_prod,Q.table_card.1]
  dsimp only
  gcongr

def scanTrials (δ : ℝ) := trialsFor (Q.testLimit (Q.freshDraws δ)) δ

/-- For all replies, even calibration failures, the observed invoice
has the decision tree's hard cap. On good reports it has the local cap. -/
def firstBill (δ : ℝ) (_x _y : V) (e : Q.Observations (Q.freshDraws δ))
    (_ω : Q.Samples) :=
  Q.charge (Q.scanTrials δ) (Q.freshDraws δ) e

def answerPrice (n k : ℕ) (o : Option (Q.Clock × Option (V × V))) :=
  o.elim (prefixCost n (Q.K+1)) (fun z => Q.powers n k z.1)

omit [MeasurableSpace (Option G.edgeSet)] [MeasurableSingletonClass (Option G.edgeSet)] in
theorem firstBill_eq (δ : ℝ) (x y : V) (e : Q.Observations (Q.freshDraws δ))
    (ω : Q.Samples) :
    Q.firstBill δ x y e ω =
      Q.answerPrice (Q.scanTrials δ) (Q.freshDraws δ) (Q.run e ω x y) := by
  simp only [firstBill, answerPrice, charge, run]
  cases Q.stop (Q.slice e none) <;> rfl

omit [MeasurableSpace (Option G.edgeSet)] [MeasurableSingletonClass (Option G.edgeSet)] in
theorem first_strategy (δ : ℝ) (x y : V) :
    Q.Strategy (Q.scanTrials δ) (Q.freshDraws δ)
      (fun e ω => (Q.run e ω x y,Q.firstBill δ x y e ω)) (Q.firstBill δ x y) := by
  have h := Strategy.map Q (Q.run_strategy (Q.scanTrials δ) (Q.freshDraws δ) x y)
    (fun z => (z,Q.answerPrice (Q.scanTrials δ) (Q.freshDraws δ) z))
  convert h using 1 <;> funext e ω <;> simp only [Q.firstBill_eq]
  exact (Q.firstBill_eq δ x y e ω).symm

def firstCall (δ : ℝ) (x y : V) : Paid (Option (Q.Clock × Option (V × V))) :=
  Q.queryLaw (Q.scanTrials δ) (Q.freshDraws δ) fun e ω =>
    (Q.run e ω x y,Q.firstBill δ x y e ω)

def scanCost (δ : ℝ) := Q.localBudget (Q.scanTrials δ) (Q.freshDraws δ)
def scanCap (δ : ℝ) := Q.coefficient (Q.scanTrials δ) (Q.freshDraws δ) * tick Q.K

theorem firstCall_cap (δ : ℝ) (x y : V) : Paid.Bound (Q.firstCall δ x y) (Q.scanCap δ) := by
  intro z hz
  unfold firstCall queryLaw at hz
  obtain ⟨u,rfl⟩ := finiteLaw_support _ _ _ hz
  exact Q.hard_cap _ _ _

theorem firstCall_good (hQ : Q.Valid) (δ : ℝ) (hδ : 0 < δ)
    {x y : V} (p : G.Walk x y) (hp : p.IsPath) (hx : G.Reachable Q.root x) :
    Paid.Meets (Q.firstCall δ x y)
      (fun z => ∃ i, z = some (i,scan Q.P p) ∧
        (∑ v ∈ zone G x, Q.c v) ≤ Q.upper i ∧ Q.upper i ≤ 1024*(∑ v ∈ zone G x, Q.c v))
      (Q.scanCost δ) δ := by
  unfold Paid.Meets firstCall
  rw [(Q.first_strategy δ x y).event]
  apply (measureReal_mono ?_).trans (Q.fresh_allow hQ δ hδ (Q.testLimit_le _))
  intro u hbad hg
  have ontime := Q.charge_on_success (Q.scanTrials δ) _ _ _ hg
  obtain ⟨i,_,lo,hi,hscan⟩ := hg
  exact hbad ⟨⟨i,hscan p hp hx,Q.upper_spec hx i lo hi⟩,
    ontime⟩

end PathPrinting.Forest.Search
