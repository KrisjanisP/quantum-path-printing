module

public import PathPrinting.PassLaw
public import PathPrinting.PassChain

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Meter

open SimpleGraph Hash Direction
variable {V : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G} {r L k : ℕ}
  (D : Meter Q r L)

def reload (σ : Q.Seeds) (τ : Fin L → Seed r) : Meter Q r L :=
  { D with σ, τ }

def emit (T a : ℕ) := Paid.send (D.run T a true) (fun w => Q.source :: w.2)

/-- Every surviving seed gets one silent rehearsal. Only the first one
which accepts is used for printing. The printing run draws fresh calls. -/
def sweep (T a : ℕ) (σ : Fin k → Q.Seeds) (τ : Fin k → Fin L → Seed r)
    (live : Fin k → Bool) : Paid (List V) :=
  chain live (fun i => (D.reload (σ i) (τ i)).run T a false)
    (fun i => (D.reload (σ i) (τ i)).emit T a) (List.finRange k)

theorem sweep_cap (T a : ℕ) (σ : Fin k → Q.Seeds) (τ : Fin k → Fin L → Seed r)
    (live : Fin k → Bool) :
    Paid.Bound (D.sweep T a σ τ live) ((k+1)*D.runCap T) := by
  have h := chain_cap (live := live) (M := D.runCap T)
    (attempt := fun i => (D.reload (σ i) (τ i)).run T a false)
    (print := fun i => (D.reload (σ i) (τ i)).emit T a)
    (fun i => (D.reload (σ i) (τ i)).run_cap T a false)
    (fun i => ((D.reload (σ i) (τ i)).run_cap T a true).send (fun w => Q.source :: w.2))
    (List.finRange k)
  rw [List.length_finRange] at h
  exact h

structure Covered (T a : ℕ) : Prop where
  valid : Q.Valid
  last : Q.h Q.m = 1
  positive : ∀ v, 1 ≤ D.c v
  ports : ∀ v, Forest.ports G v ≤ D.c v
  total : ∑ v, D.c v ≤ 2*(Fintype.card V)^2
  positions : 0 < L
  risk : 0 < D.δ
  protect : ∀ {σ : Q.Seeds} {τ : Fin L → Seed r},
    Q.rootOK σ → Q.Safe σ → Q.Tagged σ D.f D.c τ → Protected D.f D.c T a σ τ

theorem allowance_nonneg : 0 ≤ D.allowance :=
  mul_nonneg D.rate_nonneg (by unfold passRate; positivity)

variable {D} {T a : ℕ}

theorem Covered.pass_nonneg (h : D.Covered T a) : 0 ≤ D.passRisk T :=
  mul_nonneg (by positivity) (mul_nonneg (by positivity) h.risk.le)

theorem Ready.silent (h : D.Ready) (pr : Protected D.f D.c T a D.σ D.τ)
    (b : Bool) (hb : b = true ↔ Q.fullCounter D.σ ≤ Q.N^12*T) :
    Paid.Meets (D.run T a false) (· = (b,[])) D.allowance (D.passRisk T) := by
  refine (h.run pr false).weaken ?_ le_rfl le_rfl
  intro w hw
  exact Prod.ext (Bool.eq_iff_iff.mpr (hw.1.trans hb.symm)) (hw.2.1 rfl)

theorem Ready.emit (h : D.Ready) (pr : Protected D.f D.c T a D.σ D.τ)
    (hb : Q.fullCounter D.σ ≤ Q.N^12*T) :
    Paid.Meets (D.emit T a) (· = Q.route.support) D.allowance (D.passRisk T) := by
  apply (h.run pr true).send
  intro w hw
  exact hw.2.2 rfl (hw.1.mpr hb)

theorem Covered.sweep (h : D.Covered T a)
    {σ : Fin k → Q.Seeds} {τ : Fin k → Fin L → Seed r} {live : Fin k → Bool}
    (ht : ∀ i, live i = true ↔ Q.rootOK (σ i))
    (j : Fin k) (hj : Q.Accepts (σ j) T) (hp : ∀ i < j, ¬ Q.Accepts (σ i) T)
    (hs : ∀ i ≤ j, ¬ Q.Unsafe (σ i) D.f D.c (τ i)) :
    Paid.Meets (D.sweep T a σ τ live) (· = Q.route.support)
      (((k+1:ℕ):ℝ)*D.allowance) (((k+1:ℕ):ℝ)*D.passRisk T) := by
  have ok (i) (hi : i ≤ j) (hr : Q.rootOK (σ i)) :
      (D.reload (σ i) (τ i)).Ready ∧ Protected D.f D.c T a (σ i) (τ i) := by
    have safe : Q.Safe (σ i) := by_contra fun hn => hs i hi ⟨hr,.inl hn⟩
    have tags : Q.Tagged (σ i) D.f D.c (τ i) := by_contra fun hn => hs i hi ⟨hr,.inr hn⟩
    exact ⟨⟨⟨h.valid,hr,safe,h.last,h.positive,tags⟩,h.ports,h.total,h.positions,h.risk⟩,
      h.protect hr safe tags⟩
  obtain ⟨l,tail,eq⟩ := List.mem_iff_append.mp (List.mem_finRange j)
  have ord := List.pairwise_lt_finRange k
  rw [eq,List.pairwise_append] at ord
  have hn : ((l.length+2:ℕ):ℝ) ≤ ((k+1:ℕ):ℝ) := by
    have he := congrArg List.length eq
    simp only [List.length_finRange,List.length_append,List.length_cons] at he
    exact Nat.cast_le.mpr (by omega)
  obtain ⟨ready,pr⟩ := ok j le_rfl hj.1
  unfold Meter.sweep
  rw [eq]
  refine Paid.Meets.weaken ?_ (fun _ hz => hz)
    (mul_le_mul_of_nonneg_right hn D.allowance_nonneg)
    (mul_le_mul_of_nonneg_right hn h.pass_nonneg)
  apply chain_good D.allowance_nonneg h.pass_nonneg l j tail _ ((ht j).mpr hj.1)
  · exact ready.silent pr true (iff_of_true rfl hj.2)
  · exact ready.emit pr hj.2
  · intro i hi htest
    have hij := ord.2.2 i hi j (by simp)
    have hr := (ht i).mp htest
    obtain ⟨hrd,hpr⟩ := ok i hij.le hr
    exact hrd.silent hpr false (iff_of_false (by decide) (fun hb => hp i hij ⟨hr,hb⟩))

end PathPrinting.Forest.CutPlan.Meter
