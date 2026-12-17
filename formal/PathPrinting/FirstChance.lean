module

public import PathPrinting.FirstReturn

@[expose] public section
noncomputable section
namespace PathPrinting.Confidence

open scoped BigOperators
open MeasureTheory

variable {S X A B : Type}

private theorem outer_le_one' (p : PMF A) (U : Set A) : p.toOuterMeasure U ≤ 1 := by
  calc
    _ ≤ p.toOuterMeasure Set.univ := p.toOuterMeasure.mono (Set.subset_univ _)
    _ = 1 := (p.toOuterMeasure_apply_eq_one_iff _).2 (Set.subset_univ _)

theorem chance_mono {p : PMF A} {U T : Set A} (h : U ⊆ T) :
    chance p U ≤ chance p T :=
  ENNReal.toReal_mono (ne_top_of_le_ne_top (by simp) (outer_le_one' p T))
    (p.toOuterMeasure.mono h)

theorem chance_one (p : PMF A) (U : Set A) : chance p U ≤ 1 := by
  have h := ENNReal.toReal_mono (by simp : (1 : ENNReal) ≠ ⊤) (outer_le_one' p U)
  simpa [chance] using h

theorem chance_compl (p : PMF A) (U : Set A) : chance p Uᶜ = 1 - chance p U := by
  let _ : MeasurableSpace A := ⊤
  have hm (V : Set A) : MeasurableSet V := trivial
  have he (V : Set A) : p.toMeasure.real V = chance p V := by
    simp [Measure.real, chance, p.toMeasure_apply_eq_toOuterMeasure_apply (hm V)]
  have h := measureReal_compl (μ := p.toMeasure) (hm U)
  rw [he Uᶜ, he Set.univ, he U] at h
  have hu : chance p Set.univ = 1 := by
    simp [chance, (p.toOuterMeasure_apply_eq_one_iff _).2 (Set.subset_univ _)]
  simpa [hu] using h

theorem chance_union (p : PMF A) (U T : Set A) :
    chance p (U ∪ T) ≤ chance p U + chance p T := by
  let _ : MeasurableSpace A := ⊤
  have hm (V : Set A) : MeasurableSet V := trivial
  have he (V : Set A) : p.toMeasure.real V = chance p V := by
    simp [Measure.real, chance, p.toMeasure_apply_eq_toOuterMeasure_apply (hm V)]
  simpa only [he] using (measureReal_union_le (μ := p.toMeasure) U T)

theorem chance_bind_lower (p : PMF A) (f : A → PMF B) (U : Set A) (T : Set B)
    {a : ℝ} (ha : 0 ≤ a) (hf : ∀ x ∈ U, a ≤ chance (f x) T) :
    chance p U * a ≤ chance (p.bind f) T := by
  classical
  have bound : p.toOuterMeasure U * ENNReal.ofReal a ≤ (p.bind f).toOuterMeasure T := by
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
    apply tsum_le_tsum
    intro x
    by_cases hx : x ∈ U
    · have hfin := ne_top_of_le_ne_top (by simp) (outer_le_one' (f x) T)
      have h := ENNReal.ofReal_le_ofReal (hf x hx)
      rw [chance, ENNReal.ofReal_toReal hfin] at h
      simpa [Set.indicator_of_mem, hx] using mul_le_mul_right h (p x)
    · simp [Set.indicator_of_notMem, hx]
  have hfin := ne_top_of_le_ne_top (by simp) (outer_le_one' (p.bind f) T)
  have h := ENNReal.toReal_mono hfin bound
  simpa [chance, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha] using h

theorem firstReturn_immediate (step : S → PMF (S ⊕ X)) (U : Set X) (n : ℕ) (s : S) :
    chance (step s) (Sum.inr '' U) ≤ chance (firstReturn step (n+1) s) (some '' U) := by
  classical
  have h := chance_bind_lower (step s)
    (fun z => match z with | .inl t => firstReturn step n t | .inr x => PMF.pure (some x))
    (Sum.inr '' U) (some '' U) (a := 1) (by norm_num) (by
      rintro _ ⟨x, hx, rfl⟩
      simp [chance, PMF.toOuterMeasure_pure_apply, hx])
  change chance (step s) (Sum.inr '' U) * 1 ≤
    chance (firstReturn step (n+1) s) (some '' U) at h
  simpa only [mul_one] using h

end PathPrinting.Confidence
