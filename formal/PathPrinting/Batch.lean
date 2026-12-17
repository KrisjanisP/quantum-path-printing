module

public import PathPrinting.Trials

@[expose] public section

namespace PathPrinting.Confidence

open MeasureTheory
open scoped BigOperators

variable {I : Type*} [Fintype I]

/-- Independent infinite trial streams, one per finite slot. -/
noncomputable def batch (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) :
    Measure (I → ℕ → Bool) :=
  Measure.infinitePi (fun i => trials (p i) (hp i))

instance batch_probability (p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) :
    IsProbabilityMeasure (batch p hp) := by
  unfold batch
  infer_instance

noncomputable def estimate (n : ℕ) (ω : I → ℕ → Bool) (i : I) : ℝ :=
  sampleMean bit n (ω i)

lemma sampleMean_measurable (n : ℕ) : Measurable (sampleMean bit n) := by
  unfold sampleMean
  exact (Finset.measurable_sum _ (fun i _ => bit_measurable i)).div_const _

/-- Simultaneous control via a union bound, without assuming independent failure events. -/
theorem batch_failure (p q : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (ε δ η : ℝ) (n : ℕ) (hn : 0 < n) (hε : 0 ≤ ε) (hη : 0 < η)
    (hbias : ∀ i, |p i - q i| ≤ δ)
    (hlog : Real.log (2/η) ≤ 2*(n:ℝ)*ε^2) :
    (batch p hp).real {ω | ∃ i, ε+δ ≤ |estimate n ω i - q i|} ≤ Fintype.card I * η := by
  classical
  let E : I → Set (ℕ → Bool) := fun i => {ω | ε+δ ≤ |sampleMean bit n ω - q i|}
  have hmeas : ∀ i, MeasurableSet (E i) := by
    intro i
    have h := (sampleMean_measurable n).sub_const (q i)
    exact measurableSet_le measurable_const (by simpa only [Real.norm_eq_abs] using h.norm)
  have hone : ∀ i, (batch p hp).real {ω | ε+δ ≤ |estimate n ω i - q i|} ≤ η := by
    intro i
    have hmap : Measure.map (fun ω : I → ℕ → Bool => ω i) (batch p hp) = trials (p i) (hp i) :=
      Measure.infinitePi_map_eval _ _
    have heq : (batch p hp).real {ω | ε+δ ≤ |estimate n ω i - q i|} =
        (trials (p i) (hp i)).real (E i) := by
      rw [← hmap]
      have hproj : Measurable (fun ω : I → ℕ → Bool => ω i) := measurable_pi_apply i
      rw [measureReal_def, measureReal_def, Measure.map_apply hproj (hmeas i)]
      rfl
    rw [heq]
    exact trials_tail (p i) (q i) ε δ η (hp i) n hn hε hη (hbias i) hlog
  have hunion : {ω : I → ℕ → Bool | ∃ i, ε+δ ≤ |estimate n ω i - q i|} =
      ⋃ i, {ω | ε+δ ≤ |estimate n ω i - q i|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [hunion]
  calc
    _ ≤ ∑ i, (batch p hp).real {ω | ε+δ ≤ |estimate n ω i - q i|} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : I, η := Finset.sum_le_sum (fun i _ => hone i)
    _ = _ := by simp

/-- Transfer simultaneous estimate accuracy to any deterministic specification. -/
theorem batch_spec (p q : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1)
    (ε δ η : ℝ) (n : ℕ) (hn : 0 < n) (hε : 0 ≤ ε) (hη : 0 < η)
    (hbias : ∀ i, |p i - q i| ≤ δ)
    (hlog : Real.log (2/η) ≤ 2*(n:ℝ)*ε^2)
    (S : (I → ℝ) → Prop)
    (hS : ∀ est : I → ℝ, (∀ i, |est i - q i| ≤ ε+δ) → S est) :
    (batch p hp).real {ω | ¬ S (estimate n ω)} ≤ Fintype.card I * η := by
  apply (measureReal_mono (μ := batch p hp) ?_).trans
    (batch_failure p q hp ε δ η n hn hε hη hbias hlog)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  classical
  by_contra h
  apply hω
  apply hS
  intro i
  have hh : ¬ ε+δ ≤ |estimate n ω i - q i| := by
    intro hi
    exact h ⟨i, hi⟩
  exact le_of_lt (lt_of_not_ge hh)

end PathPrinting.Confidence
