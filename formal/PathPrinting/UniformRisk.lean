module

public import PathPrinting.Paid
public import PathPrinting.ChanceProd

@[expose] public section
noncomputable section

namespace PathPrinting.SeedWalk

open ProbabilityTheory MeasureTheory PathPrinting.Confidence

/-- A uniform reply with zero charge, using the discrete measurable space. -/
def uniformCall (A : Type) [Fintype A] [Nonempty A] : Paid A :=
  let _ : MeasurableSpace A := ⊤
  let _ : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  (uniformOn (Set.univ : Set A)).toPMF.map (fun a => (a, 0))

theorem uniformCall_good {A : Type} [Fintype A] [Nonempty A]
    (P : A → Prop) {δ : ℝ} (h : chance {a | ¬ P a} ≤ δ) :
    Paid.Meets (uniformCall A) P 0 δ := by
  classical
  let _ : MeasurableSpace A := ⊤
  let _ : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  unfold Paid.Meets miss uniformCall
  rw [PMF.toOuterMeasure_map_apply]
  have hs : (fun a : A => (a, 0)) ⁻¹' {y : A × ℕ | ¬ (P y.1 ∧ (y.2 : ℝ) ≤ 0)} =
      {a | ¬ P a} := by ext a; simp
  rw [hs, ← PMF.toMeasure_apply_eq_toOuterMeasure,
    Measure.toPMF_toMeasure]
  exact h

theorem uniformCall_cap (A : Type) [Fintype A] [Nonempty A] :
    Paid.Bound (uniformCall A) 0 := by
  intro y hy
  obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  exact Nat.le_refl 0

end PathPrinting.SeedWalk
