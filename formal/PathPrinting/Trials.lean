module

public import PathPrinting.Confidence
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.InfinitePi

@[expose] public section

namespace PathPrinting.Confidence

open MeasureTheory ProbabilityTheory

/-- The probability measure of countably many independent Bernoulli trials. -/
noncomputable def trials (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => bernoulliMeasure true false ⟨p, hp⟩)

instance trials_probability (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    IsProbabilityMeasure (trials p hp) := by
  unfold trials
  infer_instance

def bit (i : ℕ) (ω : ℕ → Bool) : ℝ := if ω i then 1 else 0

lemma bit_measurable (i : ℕ) : Measurable (bit i) := by
  exact (measurable_of_finite (fun b : Bool => if b then (1:ℝ) else 0)).comp (measurable_pi_apply i)

lemma bit_independent (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    iIndepFun bit (trials p hp) := by
  unfold trials bit
  exact iIndepFun_infinitePi (fun _ => measurable_of_finite (fun b : Bool => if b then (1:ℝ) else 0))

lemma bit_range (i : ℕ) (ω : ℕ → Bool) : bit i ω ∈ Set.Icc (0:ℝ) 1 := by
  unfold bit
  cases ω i <;> norm_num

lemma bit_expectation (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) (i : ℕ) :
    ∫ ω, bit i ω ∂(trials p hp) = p := by
  let f : Bool → ℝ := fun b => if b then 1 else 0
  have hf : Measurable f := measurable_of_finite f
  have hm := integral_map (μ := trials p hp) (measurable_pi_apply i).aemeasurable hf.stronglyMeasurable.aestronglyMeasurable
  have he : Measure.map (fun ω : ℕ → Bool => ω i) (trials p hp) =
      bernoulliMeasure true false ⟨p,hp⟩ := Measure.infinitePi_map_eval _ _
  rw [he, integral_bernoulliMeasure] at hm
  simpa [f, bit] using hm.symm

lemma trials_tail (p q ε δ η : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (n : ℕ) (hn : 0 < n) (hε : 0 ≤ ε) (hη : 0 < η) (hbias : |p-q| ≤ δ)
    (hlog : Real.log (2/η) ≤ 2*(n:ℝ)*ε^2) :
    (trials p hp).real {ω | ε+δ ≤ |sampleMean bit n ω - q|} ≤ η := by
  apply sample_mean_bias_tail_le (trials p hp) bit p q ε δ η n hn hε hη
    bit_measurable (bit_independent p hp) ?_ (bit_expectation p hp) hbias hlog
  intro i
  exact Filter.Eventually.of_forall (bit_range i)

end PathPrinting.Confidence
