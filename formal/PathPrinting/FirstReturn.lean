module

public import PathPrinting.KernelRisk

@[expose] public section
noncomputable section
namespace PathPrinting.Confidence

open scoped BigOperators

variable {S X A B : Type}

def firstReturn (step : S → PMF (S ⊕ X)) : ℕ → S → PMF (Option X)
  | 0, _ => PMF.pure none
  | n + 1, s => (step s).bind fun z => match z with
    | .inl t => firstReturn step n t
    | .inr x => PMF.pure (some x)

def chance (p : PMF A) (s : Set A) : ℝ :=
  (p.toOuterMeasure s).toReal

private theorem outer_le_one (p : PMF A) (s : Set A) : p.toOuterMeasure s ≤ 1 := by
  calc
    p.toOuterMeasure s ≤ p.toOuterMeasure Set.univ := p.toOuterMeasure.mono (Set.subset_univ _)
    _ = 1 := (p.toOuterMeasure_apply_eq_one_iff _).2 (Set.subset_univ _)

private theorem chance_bind_bound (p : PMF A) (f : A → PMF B) (event : Set B)
    (stop cont : Set A) (c : ℝ) (hc : 0 ≤ c)
    (hf : ∀ x, (f x).toOuterMeasure event ≤
      stop.indicator (fun _ => (1 : ENNReal)) x +
      cont.indicator (fun _ => ENNReal.ofReal c) x) :
    chance (p.bind f) event ≤ chance p stop + chance p cont * c := by
  classical
  have bound : (p.bind f).toOuterMeasure event ≤
      p.toOuterMeasure stop + p.toOuterMeasure cont * ENNReal.ofReal c := by
    rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
    calc
      _ ≤ ∑' x, (stop.indicator p x + cont.indicator p x * ENNReal.ofReal c) := by
        apply tsum_le_tsum
        intro x
        have h := mul_le_mul_right (hf x) (p x)
        by_cases hs : x ∈ stop <;> by_cases ht : x ∈ cont <;>
          simpa [Set.indicator_of_mem, Set.indicator_of_notMem, hs, ht, mul_add] using h
      _ = _ := by rw [tsum_add, ENNReal.tsum_mul_right]
  have hs := ne_top_of_le_ne_top (by simp) (outer_le_one p stop)
  have ht := ne_top_of_le_ne_top (by simp) (outer_le_one p cont)
  have hm : p.toOuterMeasure cont * ENNReal.ofReal c ≠ ⊤ :=
    ENNReal.mul_ne_top ht ENNReal.ofReal_ne_top
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hs, hm⟩) bound
  rw [ENNReal.toReal_add hs hm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h
  exact h

theorem firstReturn_bound (step : S → PMF (S ⊕ X)) (bad : Set X)
    {a b : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 ≤ b)
    (hcont : ∀ s, chance (step s) (Set.range Sum.inl) ≤ 1-a)
    (hbad : ∀ s, chance (step s) (Sum.inr '' bad) ≤ b)
    (n : ℕ) (s : S) :
    chance (firstReturn step n s) (some '' bad) ≤ b/a ∧
      chance (firstReturn step n s) {none} ≤ (1-a)^n := by
  classical
  have hc : 0 ≤ 1-a := sub_nonneg.mpr ha'
  have hd : 0 ≤ b/a := div_nonneg hb (le_of_lt ha)
  induction n generalizing s with
  | zero =>
    simp [firstReturn, chance, PMF.toOuterMeasure_pure_apply, hd]
  | succ n ih =>
    constructor
    · have h := chance_bind_bound (step s)
        (fun z => match z with | .inl t => firstReturn step n t | .inr x => PMF.pure (some x))
        (some '' bad) (Sum.inr '' bad) (Set.range Sum.inl) (b/a) hd (by
          intro z
          cases z with
          | inl t =>
            have hf := ne_top_of_le_ne_top (by simp) (outer_le_one (firstReturn step n t) (some '' bad))
            have ht := ENNReal.ofReal_le_ofReal (ih t).1
            rw [chance, ENNReal.ofReal_toReal hf] at ht
            simpa using ht
          | inr x =>
            by_cases hx : x ∈ bad <;>
              simp [PMF.toOuterMeasure_pure_apply, hx])
      change chance (firstReturn step (n+1) s) (some '' bad) ≤ _ at h
      calc
        _ ≤ chance (step s) (Sum.inr '' bad) + chance (step s) (Set.range Sum.inl) * (b/a) := h
        _ ≤ b + (1-a)*(b/a) := add_le_add (hbad s) (mul_le_mul_of_nonneg_right (hcont s) hd)
        _ = b/a := by field_simp; ring
    · have h := chance_bind_bound (step s)
        (fun z => match z with | .inl t => firstReturn step n t | .inr x => PMF.pure (some x))
        {none} ∅ (Set.range Sum.inl) ((1-a)^n) (pow_nonneg hc _) (by
          intro z
          cases z with
          | inl t =>
            have hf := ne_top_of_le_ne_top (by simp) (outer_le_one (firstReturn step n t) {none})
            have ht := ENNReal.ofReal_le_ofReal (ih t).2
            rw [chance, ENNReal.ofReal_toReal hf] at ht
            simpa using ht
          | inr x => simp [PMF.toOuterMeasure_pure_apply])
      change chance (firstReturn step (n+1) s) {none} ≤ _ at h
      have hz : chance (step s) ∅ = 0 := by simp [chance]
      calc
        _ ≤ chance (step s) ∅ + chance (step s) (Set.range Sum.inl) * (1-a)^n := h
        _ ≤ (1-a)*(1-a)^n := by simpa [hz] using mul_le_mul_of_nonneg_right (hcont s) (pow_nonneg hc n)
        _ = (1-a)^(n+1) := by rw [pow_succ]; ring

end PathPrinting.Confidence
