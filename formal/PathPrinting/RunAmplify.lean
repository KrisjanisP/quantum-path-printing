module

public import PathPrinting.EndLoop
public import PathPrinting.RowRisk
public import PathPrinting.BallSignal

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open MeasureTheory ProbabilityTheory Confidence
open scoped BigOperators
local instance amplifyMeasurable : MeasurableSpace Bool := ⊤

def amplify (p : PMF Bool) (n cost : ℕ) (r : ℝ) : Paid Bool :=
  (chargedRow p.toMeasure n cost).send fun d =>
    decide (1-r/2 ≤ sampleMean bit n (Balls.pad false d))

theorem amplify_meets (p : PMF Bool) (n cost : ℕ) (r δ : ℝ)
    (hr : 0 < r) (hn : 0 < n) (hδ : 0 < δ)
    (hlog : Real.log (2/δ) ≤ 2*(n:ℝ)*(r/4)^2) :
    Paid.Meets (amplify p n cost r)
      (fun b => (chance p {false} ≥ r → b = false) ∧
        (chance p {false} ≤ r/4 → b = true)) ((n:ℝ)*cost) δ := by
  classical
  let μ := p.toMeasure
  let ν := Measure.infinitePi (fun _ : ℕ => μ)
  let Y : ℕ → (ℕ → Bool) → ℝ := bit
  let flag : Bool → ℝ := fun b => if b then 1 else 0
  have hf : Measurable flag := measurable_of_finite flag
  have hmeas : ∀ i, Measurable (Y i) := fun i => hf.comp (measurable_pi_apply i)
  have hind : iIndepFun Y ν := iIndepFun_infinitePi (fun _ : ℕ => hf)
  have hb : ∀ i, ∀ᵐ ω ∂ν, Y i ω ∈ Set.Icc (0:ℝ) 1 := by
    intro i
    filter_upwards with ω
    cases h : ω i <;> simp [Y, bit, h]
  have hmean : ∀ i, ∫ ω, Y i ω ∂ν = μ.real {true} := by
    intro i
    have hm := integral_map (μ := ν) (measurable_pi_apply i).aemeasurable hf.stronglyMeasurable.aestronglyMeasurable
    have he : Measure.map (fun ω : ℕ → Bool => ω i) ν = μ := Measure.infinitePi_map_eval _ _
    rw [he] at hm
    have hi : ∫ x, flag x ∂μ = μ.real {true} := by
      simpa [flag, Set.indicator] using (integral_indicator_one (μ := μ)
        (s := ({true} : Set Bool)) (Set.toFinite _).measurableSet)
    exact hm.symm.trans hi
  have hc : μ.real {true} = 1 - chance p {false} := by
    have hs : ({true} : Set Bool) = ({false} : Set Bool)ᶜ := by ext b; cases b <;> simp
    rw [hs, measureReal_compl (Set.toFinite _).measurableSet]
    have hc : μ.real {false} = chance p {false} := by
      rw [Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (Set.toFinite _).measurableSet]
      rfl
    rw [hc]
    change (μ Set.univ).toReal - chance p {false} = 1 - chance p {false}
    rw [measure_univ, ENNReal.toReal_one]
  have ht := sample_mean_tail_le ν Y (μ.real {true}) (r/4) δ n hn (by positivity) hδ hmeas hind hb hmean hlog
  apply Paid.Meets.send (P := fun d => |sampleMean bit n (Balls.pad false d) - μ.real {true}| < r/4)
  · apply chargedRow_meets
    apply (measureReal_mono (μ := ν) ?_).trans ht
    intro ω hω
    simp only [Set.mem_ofPred_eq, not_lt] at hω ⊢
    have heq : sampleMean bit n (Balls.pad false (fun i : Fin n => ω i.val)) = sampleMean Y n ω := by
      unfold sampleMean
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      simp [Balls.pad, Finset.mem_range.mp hi, Y, bit]
    simpa [heq] using hω
  · intro d hd
    constructor <;> intro hp
    · apply decide_eq_false_iff_not.mpr
      have := (abs_lt.mp hd).2
      rw [hc] at this
      linarith
    · apply decide_eq_true_iff.mpr
      have := (abs_lt.mp hd).1
      rw [hc] at this
      linarith
end PathPrinting.Electrical
