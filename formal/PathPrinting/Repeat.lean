module

public import PathPrinting.Trials

@[expose] public section
noncomputable section

namespace PathPrinting.Confidence

open MeasureTheory ProbabilityTheory

theorem miss_trials (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    (trials p hp).real {ω | ∀ i < k, ω i = false} = (1-p)^k := by
  classical
  have hset : {ω : ℕ → Bool | ∀ i < k, ω i = false} =
      Set.pi (↑(Finset.range k) : Set ℕ) (fun _ => {false}) := by
    ext ω
    simp [Set.mem_pi]
  rw [hset]
  unfold Measure.real trials
  rw [Measure.infinitePi_pi _ (by intros; exact MeasurableSet.singleton false)]
  simp only [Finset.prod_const, Finset.card_range, ENNReal.toReal_pow]
  have hsingle : (bernoulliMeasure true false ⟨p,hp⟩).real {false} = 1-p := by
    exact bernoulliMeasure_real_apply_of_notMem_of_mem ⟨p,hp⟩
      (MeasurableSet.singleton false) (by simp) (by simp)
  exact congrArg (fun x : ℝ => x^k) hsingle

theorem miss_at_least (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (k : ℕ)
    {ρ : ℝ} (hρ : ρ ≤ p) :
    (trials p hp).real {ω | ∀ i < k, ω i = false} ≤ (1-ρ)^k := by
  rw [miss_trials]
  exact pow_le_pow_left₀ (by linarith [hp.2]) (by linarith) k

end PathPrinting.Confidence
