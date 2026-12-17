module

public import PathPrinting.FreshPass

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open SimpleGraph Hash Direction Terminal
variable {V A : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G}
  {k r L J T a n : ℕ} {f : V ↪ Bits r} {c : V → ℕ}
  {cut : A → Q.Seeds} {tag : A → Fin L → Seed r}
  {w : Fin k → A} {e : Fin k → Schedule.Index J → ℝ}

/-- Data needed by each fresh traversal, determined by the tapes and
root decisions before the first traversal measurement. -/
def Eligible (f : V ↪ Bits r) (c : V → ℕ) (T a : ℕ)
    (σ : Q.Seeds) (τ : Fin L → Seed r) : Prop :=
  Sound σ f c τ ∧ Protected f c T a σ τ

/-- There is a first accepting survivor, and *all* earlier measured
survivors are eligible failures of the counter test. The negative
counter test is deduced by running a correct witness, not assumed. -/
theorem Outcome.survivors (h : Outcome f c T a cut tag w n e)
    (hv : Q.Valid) (hm : Q.h Q.m = 1) (hc : ∀ v, 1 ≤ c v) :
    let B := Q.N^12*T
    ∃ j, (∀ i < j, passes (e i) = true →
      Eligible f c T a (cut (w i)) (tag (w i)) ∧ B < Q.fullCounter (cut (w i))) ∧
      passes (e j) = true ∧ Eligible f c T a (cut (w j)) (tag (w j)) ∧
      Q.fullCounter (cut (w j)) ≤ B := by
  intro B
  obtain ⟨test,j,prev,hj,hp,pr⟩ := h
  obtain ⟨hr,hs,ht,hb⟩ := hp.1
  refine ⟨j,?_,hj,⟨⟨hv,hr,hs,hm,hc,ht⟩,pr⟩,hb⟩
  intro i hi he
  have hr' := (test i).2.1.mp he
  obtain ⟨rej,pr'⟩ := prev i hi he
  obtain ⟨hs',ht',reject⟩ := rej hr'
  refine ⟨⟨⟨hv,hr',hs',hm,hc,ht'⟩,pr'⟩,?_⟩
  have hi' := Answers.ideal_correct hv (cut (w i)) f c (tag (w i))
  obtain ⟨b,us,vs,rest,_,_,guard,_,_,halt,enter⟩ := reject _ hi'
  rcases (hi'.exact hv hr' hc ht').completed hv hr' hs' hm guard halt with ha | hb
  · rw [ha.2.1] at enter
    contradiction
  · exact hb.1

end PathPrinting.Forest.CutPlan
