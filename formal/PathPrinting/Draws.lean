module

public import PathPrinting.Trials

@[expose] public section
noncomputable section

namespace PathPrinting.Confidence
open MeasureTheory
open scoped BigOperators

variable {X : Type*} [MeasurableSpace X]

theorem miss_set (μ : Measure X) [IsProbabilityMeasure μ] (S : Set X)
    (hS : MeasurableSet S) (k : ℕ) {ρ : ℝ} (hρ : ρ ≤ μ.real S) :
    (Measure.infinitePi (fun _ : ℕ => μ)).real {ω | ∀ i < k, ω i ∉ S} ≤
      (1-ρ)^k := by
  classical
  have hset : {ω : ℕ → X | ∀ i < k, ω i ∉ S} =
      Set.pi (↑(Finset.range k) : Set ℕ) (fun _ => Sᶜ) := by
    ext ω
    simp [Set.mem_pi]
  have heq : (Measure.infinitePi (fun _ : ℕ => μ)).real
      {ω | ∀ i < k, ω i ∉ S} = (1-μ.real S)^k := by
    rw [hset]
    unfold Measure.real
    rw [Measure.infinitePi_pi _ (by intros; exact hS.compl)]
    simp only [Finset.prod_const, Finset.card_range, ENNReal.toReal_pow]
    have hc : μ.real Sᶜ = 1 - μ.real S := by
      rw [measureReal_compl hS]
      simp
    exact congrArg (fun x : ℝ => x^k) hc
  rw [heq]
  have hn : 0 ≤ 1 - μ.real S := by
    simp
  exact pow_le_pow_left₀ hn (by linarith) k

theorem miss_table {A : Type*} [Fintype A] (μ : A → Measure X)
    [∀ a, IsProbabilityMeasure (μ a)] (S : A → Set X)
    (hS : ∀ a, MeasurableSet (S a)) (k : ℕ) {ρ : ℝ}
    (hρ : ∀ a, ρ ≤ (μ a).real (S a)) :
    (Measure.infinitePi (fun a => Measure.infinitePi (fun _ : ℕ => μ a))).real
      {ω | ∃ a, ∀ i < k, ω a i ∉ S a} ≤ Fintype.card A * (1-ρ)^k := by
  classical
  let E : A → Set (ℕ → X) := fun a => {ω | ∀ i < k, ω i ∉ S a}
  have hmeas : ∀ a, MeasurableSet (E a) := by
    intro a
    have heq : E a = ⋂ i ∈ Finset.range k, (fun ω : ℕ → X => ω i) ⁻¹' (S a)ᶜ := by
      ext ω
      simp [E]
    rw [heq]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      (hS a).compl.preimage (measurable_pi_apply i)
  let ν : Measure (A → ℕ → X) :=
    Measure.infinitePi (fun a => Measure.infinitePi (fun _ : ℕ => μ a))
  have hone : ∀ a, ν.real {ω | ∀ i < k, ω a i ∉ S a} ≤ (1-ρ)^k := by
    intro a
    have hmap : Measure.map (fun ω : A → ℕ → X => ω a) ν =
        Measure.infinitePi (fun _ : ℕ => μ a) := Measure.infinitePi_map_eval _ _
    have heq : ν.real {ω | ∀ i < k, ω a i ∉ S a} =
        (Measure.infinitePi (fun _ : ℕ => μ a)).real (E a) := by
      rw [← hmap, measureReal_def, measureReal_def,
        Measure.map_apply (measurable_pi_apply a) (hmeas a)]
      rfl
    rw [heq]
    exact miss_set (μ a) (S a) (hS a) k (hρ a)
  change ν.real _ ≤ _
  have hunion : {ω : A → ℕ → X | ∃ a, ∀ i < k, ω a i ∉ S a} =
      ⋃ a, {ω | ∀ i < k, ω a i ∉ S a} := by
    ext ω
    simp
  rw [hunion]
  calc
    _ ≤ ∑ a, ν.real {ω | ∀ i < k, ω a i ∉ S a} := measureReal_iUnion_fintype_le _
    _ ≤ ∑ _a : A, (1-ρ)^k := Finset.sum_le_sum (fun a _ => hone a)
    _ = _ := by simp

end PathPrinting.Confidence
