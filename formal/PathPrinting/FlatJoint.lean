module

public import PathPrinting.FlatObserve

@[expose] public section
noncomputable section
namespace PathPrinting.Flat

variable {P : Pricing} {V S : Type} {r : Flat P V S} {k m a : ℕ} {x : S}
  {p : Output V} {t δ : ℝ} {ok : Option Bool × List V → Prop}

def OnTime (ok : Option Bool × List V → Prop) (t : ℝ) (a : ℕ)
    (z : (Option Bool × List V) × ℕ) :=
  ok z.1 ∧ (z.2:ℝ) ≤ 5*t+a

theorem Implements.observed (h : Implements r x p m a) (hk : 5*m+a ≤ k) :
    (observe r k x).send Prod.fst = p ∧
    ∀ z ∈ (observe r k x).support,
      (z.1.1,z.2) ∈ p.support ∧ z.2 ≤ m ∧ z.1.2 ≤ 5*z.2+a ∧ z.1.1.2.length ≤ z.1.2 := by
  obtain ⟨hs,he⟩ := h.run_eq k hk
  refine ⟨(observe_send r k x).trans he,fun z hz => ?_⟩
  have ht := observe_path hs z hz
  exact ⟨(h.paths _).mpr ⟨_,ht⟩,h.cost _ _ ht⟩

/-- In the joint law of output, steps and bill, adding the step bound
to the successful event costs exactly zero extra failure probability. -/
theorem Implements.joint_iff (h : Implements r x p m a) (hk : 5*m+a ≤ k) :
    (observe r k x).Meets (OnTime ok t a) t δ ↔ p.Meets ok t δ := by
  obtain ⟨he,hc⟩ := h.observed hk
  rw [← he,Paid.meets_send_iff]
  unfold Paid.Meets Confidence.miss
  suffices hh : (observe r k x).toOuterMeasure {z | ¬ (OnTime ok t a z.1 ∧ (z.2:ℝ) ≤ t)} =
      (observe r k x).toOuterMeasure {z | ¬ (ok z.1.1 ∧ (z.2:ℝ) ≤ t)} by rw [hh]
  apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
  ext z
  simp only [Set.mem_inter_iff,Set.mem_ofPred_eq]
  by_cases hz : z ∈ (observe r k x).support
  · have hb : (z.1.2:ℝ) ≤ 5*(z.2:ℝ)+a := by exact_mod_cast (hc z hz).2.2.1
    have ht (hu : (z.2:ℝ) ≤ t) : (z.1.2:ℝ) ≤ 5*t+a := by linarith
    simp only [OnTime]
    tauto
  · simp [hz]

end PathPrinting.Flat
