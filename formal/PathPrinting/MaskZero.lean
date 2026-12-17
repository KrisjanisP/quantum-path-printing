module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section

namespace PathPrinting.Blocks.Thin

open scoped BigOperators Classical

/-- A bound on all nonempty sign moments bounds the discrepancy of an all-positive event. -/
theorem cozero {Ω I : Type} [Fintype Ω] [DecidableEq I]
    (sign : Ω → I → ℝ) (hsign : ∀ ω i, sign ω i = 1 ∨ sign ω i = -1)
    {E : ℝ} (hE : 0 ≤ E)
    (hbias : ∀ t : Finset I, t.Nonempty → |∑ ω, ∏ i ∈ t, sign ω i| ≤ E)
    (s : Finset I) :
    |(∑ ω, if ∀ i ∈ s, sign ω i = 1 then (1 : ℝ) else 0) -
        (Fintype.card Ω : ℝ) * (1 / 2 : ℝ) ^ s.card| ≤ E := by
  let q : ℝ := (1 / 2 : ℝ) ^ s.card
  have hq : 0 ≤ q := pow_nonneg (by norm_num) _
  have hscale : q * (2 : ℝ) ^ s.card = 1 := by
    dsimp [q]
    rw [← mul_pow]
    norm_num
  have hind (ω : Ω) :
      (if ∀ i ∈ s, sign ω i = 1 then (1 : ℝ) else 0) =
        q * (∏ i ∈ s, (1 + sign ω i)) := by
    by_cases hall : ∀ i ∈ s, sign ω i = 1
    · have hprod : (∏ i ∈ s, (1 + sign ω i)) = (2 : ℝ) ^ s.card := by
        rw [← Finset.prod_const]
        exact Finset.prod_congr rfl fun i hi => by rw [hall i hi]; norm_num
      rw [ite_eq_left hall, hprod, hscale]
    · obtain ⟨i, hi, hne⟩ : ∃ i ∈ s, sign ω i ≠ 1 := by
        simpa only [not_forall, Classical.not_imp, exists_prop] using hall
      have hprod : (∏ i ∈ s, (1 + sign ω i)) = 0 :=
        Finset.prod_eq_zero (f := fun i => 1 + sign ω i) hi (by
          rw [(hsign ω i).resolve_left hne]
          norm_num)
      rw [ite_eq_right hall, hprod, mul_zero]
  let moment (t : Finset I) : ℝ := ∑ ω, ∏ i ∈ t, sign ω i
  have hsum : (∑ ω, if ∀ i ∈ s, sign ω i = 1 then (1 : ℝ) else 0) =
      q * (∑ t ∈ s.powerset, moment t) := by
    calc
      _ = ∑ ω : Ω, q * (∑ t ∈ s.powerset, ∏ i ∈ t, sign ω i) :=
        Finset.sum_congr rfl fun ω _ => by rw [hind ω, Finset.prod_one_add]
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]
  let p := s.powerset.erase ∅
  have hzero : moment ∅ = (Fintype.card Ω : ℝ) := by simp [moment]
  have hsplit : (∑ t ∈ p, moment t) + (Fintype.card Ω : ℝ) =
      ∑ t ∈ s.powerset, moment t := by
    simpa only [hzero] using
      Finset.sum_erase_add s.powerset moment (Finset.empty_mem_powerset s)
  have hcard : (p.card : ℝ) ≤ (2 : ℝ) ^ s.card := by
    have hc : p.card ≤ 2 ^ s.card := by
      simpa only [Finset.card_powerset] using
        Finset.card_le_card (Finset.erase_subset ∅ s.powerset)
    exact_mod_cast hc
  change |(∑ ω, if ∀ i ∈ s, sign ω i = 1 then (1 : ℝ) else 0) -
    (Fintype.card Ω : ℝ) * q| ≤ E
  calc
    _ = q * |∑ t ∈ p, moment t| := by
      rw [hsum, ← hsplit, mul_add, mul_comm (Fintype.card Ω : ℝ) q, add_sub_cancel_right,
        abs_mul, abs_of_nonneg hq]
    _ ≤ q * (∑ t ∈ p, |moment t|) :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hq
    _ ≤ q * (∑ _t ∈ p, E) := by
      apply mul_le_mul_of_nonneg_left _ hq
      exact Finset.sum_le_sum fun t ht =>
        hbias t (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase ht))
    _ = q * ((p.card : ℝ) * E) := by simp
    _ ≤ q * ((2 : ℝ) ^ s.card * E) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard hE) hq
    _ = E := by rw [← mul_assoc, hscale, one_mul]

/-- The product of block indicators is the all-positive event on the corresponding rectangle. -/
theorem mask_moment {Ω EIdx : Type} [Fintype Ω] [DecidableEq EIdx] {d : ℕ}
    (sign : Ω → EIdx × Fin d → ℝ)
    (hsign : ∀ ω i, sign ω i = 1 ∨ sign ω i = -1)
    {E : ℝ} (hE : 0 ≤ E)
    (hbias : ∀ t : Finset (EIdx × Fin d), t.Nonempty → |∑ ω, ∏ i ∈ t, sign ω i| ≤ E)
    (s : Finset EIdx) :
    |(∑ ω, ∏ i ∈ s, if ∀ j : Fin d, sign ω (i, j) = 1 then (1 : ℝ) else 0) -
        (Fintype.card Ω : ℝ) * ((1 / 2 : ℝ) ^ d) ^ s.card| ≤ E := by
  let t := s ×ˢ (Finset.univ : Finset (Fin d))
  have heq (ω : Ω) :
      (∏ i ∈ s, if ∀ j : Fin d, sign ω (i, j) = 1 then (1 : ℝ) else 0) =
        (if ∀ p ∈ t, sign ω p = 1 then (1 : ℝ) else 0) := by
    have hiff : (∀ p ∈ t, sign ω p = 1) ↔ ∀ i ∈ s, ∀ j : Fin d, sign ω (i, j) = 1 := by
      constructor
      · intro h i hi j
        exact h (i, j) (Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩)
      · intro h p hp
        exact h p.1 (Finset.mem_product.mp hp).1 p.2
    by_cases hall : ∀ i ∈ s, ∀ j : Fin d, sign ω (i, j) = 1
    · rw [ite_eq_left (hiff.mpr hall)]
      calc
        _ = ∏ _i ∈ s, (1 : ℝ) :=
          Finset.prod_congr rfl fun i hi => ite_eq_left (hall i hi)
        _ = 1 := Finset.prod_const_one
    · rw [ite_eq_right (hiff.not.mpr hall)]
      obtain ⟨i, hi, hne⟩ : ∃ i ∈ s, ¬∀ j : Fin d, sign ω (i, j) = 1 := by
        simpa only [not_forall, Classical.not_imp, exists_prop] using hall
      exact Finset.prod_eq_zero
        (f := fun i => if ∀ j : Fin d, sign ω (i, j) = 1 then (1 : ℝ) else 0)
        hi (ite_eq_right hne)
  have hcard : t.card = d * s.card := by
    dsimp [t]
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]
  have h := cozero sign hsign hE hbias t
  rw [hcard, pow_mul] at h
  simpa only [heq] using h

end PathPrinting.Blocks.Thin
