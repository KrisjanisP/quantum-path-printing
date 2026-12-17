module

public import PathPrinting.Toeplitz
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace PathPrinting.Hash

open scoped BigOperators

noncomputable def indicator {r : ℕ} (B : Finset (Bits r)) (v : Bits r) : ℝ :=
  if v ∈ B then 1 else 0

noncomputable def hits {r : ℕ} (X B : Finset (Bits r)) (s : Seed r) : ℝ :=
  ((X.filter fun x => hash s x ∈ B).card : ℝ)

noncomputable def hitRate {r : ℕ} (B : Finset (Bits r)) : ℝ :=
  (B.card : ℝ) / (2:ℝ)^r

noncomputable def hitMean {r : ℕ} (X B : Finset (Bits r)) : ℝ :=
  (X.card : ℝ) * hitRate B

lemma sum_pair_outputs {r : ℕ} (x y : Bits r) (hxy : x ≠ y)
    (f : Bits r × Bits r → ℝ) :
    (∑ s : Seed r, f (hash s x, hash s y)) =
      (2:ℝ)^(r-1) * ∑ z, f z := by
  classical
  let g : Seed r → Bits r × Bits r := fun s => (hash s x, hash s y)
  rw [← Fintype.sum_fiberwise g (fun s => f (g s))]
  calc
    _ = ∑ z, ((Fintype.card (PairFiber x y z) : ℝ) * f z) := by
      apply Finset.sum_congr rfl
      intro z hz
      calc
        _ = ∑ _s : PairFiber x y z, f z := by
          apply Finset.sum_congr rfl
          intro s hs
          exact congrArg f s.property
        _ = _ := by simp
    _ = _ := by
      simp only [← Nat.card_eq_fintype_card, pairFiber_card x y hxy, Nat.cast_pow,
        Nat.cast_ofNat, ← Finset.mul_sum]

lemma seed_count_real (r : ℕ) (hr : 0 < r) :
    (Fintype.card (Seed r) : ℝ) = (2:ℝ)^(r-1) * ((2:ℝ)^r * (2:ℝ)^r) := by
  rw [← Nat.card_eq_fintype_card, seed_card r hr]
  push_cast
  have hn : 3*r-1 = (r-1)+(r+r) := by omega
  rw [hn, pow_add, pow_add]

theorem joint_marginal {r : ℕ} (hr : 0 < r) (x y : Bits r) (hxy : x ≠ y)
    (B C : Finset (Bits r)) :
    (∑ s : Seed r, indicator B (hash s x) * indicator C (hash s y)) =
      (Fintype.card (Seed r) : ℝ) * hitRate B * hitRate C := by
  classical
  rw [sum_pair_outputs x y hxy (fun z => indicator B z.1 * indicator C z.2)]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have hB : (∑ v : Bits r, indicator B v) = (B.card : ℝ) := by
    simp [indicator]
  have hC : (∑ v : Bits r, indicator C v) = (C.card : ℝ) := by
    simp [indicator]
  rw [hB, hC, seed_count_real r hr]
  unfold hitRate
  have hd : (2:ℝ)^r ≠ 0 := by positivity
  field_simp

theorem marginal {r : ℕ} (hr : 0 < r) (x : Bits r) (B : Finset (Bits r)) :
    (∑ s : Seed r, indicator B (hash s x)) =
      (Fintype.card (Seed r) : ℝ) * hitRate B := by
  classical
  let y : Bits r := x + 1
  have hxy : x ≠ y := by
    intro h
    have he := congrFun h ⟨0, hr⟩
    simp [y] at he
  have hj := joint_marginal hr x y hxy B Finset.univ
  have hu : hitRate (Finset.univ : Finset (Bits r)) = 1 := by
    unfold hitRate
    simp [ZMod.card]
  simpa [indicator, hu] using hj

lemma hits_eq_sum {r : ℕ} (X B : Finset (Bits r)) (s : Seed r) :
    hits X B s = ∑ x ∈ X, indicator B (hash s x) := by
  classical
  unfold hits
  rw [Finset.card_filter, Nat.cast_sum]
  simp [indicator]

theorem sum_hits {r : ℕ} (hr : 0 < r) (X B : Finset (Bits r)) :
    (∑ s : Seed r, hits X B s) =
      (Fintype.card (Seed r) : ℝ) * hitMean X B := by
  classical
  simp_rw [hits_eq_sum]
  rw [Finset.sum_comm]
  simp only [marginal hr, Finset.sum_const, nsmul_eq_mul, hitMean]
  ring

lemma indicator_sq {r : ℕ} (B : Finset (Bits r)) (v : Bits r) :
    indicator B v * indicator B v = indicator B v := by
  classical
  simp [indicator]

lemma centered_pair_sum {r : ℕ} (hr : 0 < r) (x y : Bits r)
    (B : Finset (Bits r)) :
    (∑ s : Seed r, (indicator B (hash s x) - hitRate B) *
      (indicator B (hash s y) - hitRate B)) =
      if x = y then (Fintype.card (Seed r) : ℝ) * hitRate B * (1-hitRate B) else 0 := by
  classical
  have hm₁ := marginal hr x B
  have hm₂ := marginal hr y B
  have hp : (∑ s : Seed r, indicator B (hash s x) * indicator B (hash s y)) =
      if x = y then (Fintype.card (Seed r) : ℝ) * hitRate B
      else (Fintype.card (Seed r) : ℝ) * hitRate B * hitRate B := by
    by_cases h : x = y
    · subst y
      simpa only [ite_true, indicator_sq] using hm₁
    · simpa only [ite_eq_right h] using joint_marginal hr x y h B B
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
  simp only [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hp, hm₁, hm₂]
  split <;> ring

theorem sum_hits_variance {r : ℕ} (hr : 0 < r) (X B : Finset (Bits r)) :
    (∑ s : Seed r, (hits X B s - hitMean X B)^2) =
      (Fintype.card (Seed r) : ℝ) * hitMean X B * (1-hitRate B) := by
  classical
  have hc : ∀ s : Seed r, hits X B s - hitMean X B =
      ∑ x ∈ X, (indicator B (hash s x) - hitRate B) := by
    intro s
    rw [hits_eq_sum, Finset.sum_sub_distrib]
    simp [hitMean]
  simp_rw [hc, pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := X), centered_pair_sum hr]
  have hh : ∀ x ∈ X, (∑ y ∈ X, if x = y then
      (Fintype.card (Seed r) : ℝ) * hitRate B * (1-hitRate B) else 0) =
      (Fintype.card (Seed r) : ℝ) * hitRate B * (1-hitRate B) := by
    intro x hx
    rw [Finset.sum_ite_eq]
    simp [hx]
  rw [Finset.sum_congr rfl hh]
  simp only [Finset.sum_const, nsmul_eq_mul, hitMean]
  ring

noncomputable def misses {r : ℕ} (X B : Finset (Bits r)) : Finset (Seed r) :=
  Finset.univ.filter (fun s => hits X B s = 0)

theorem miss_fraction_le {r : ℕ} (hr : 0 < r) (X B : Finset (Bits r))
    (hμ : 0 < hitMean X B) :
    ((misses X B).card : ℝ) / (Fintype.card (Seed r) : ℝ) ≤ 1 / hitMean X B := by
  classical
  have hN : (0 : ℝ) < Fintype.card (Seed r) := by
    rw [seed_count_real r hr]
    positivity
  have hp : 0 ≤ hitRate B := by
    unfold hitRate
    positivity
  have hs : (∑ s ∈ misses X B, (hits X B s - hitMean X B)^2) =
      ((misses X B).card : ℝ) * (hitMean X B)^2 := by
    calc
      _ = ∑ _s ∈ misses X B, (hitMean X B)^2 := by
        apply Finset.sum_congr rfl
        intro s hs
        have hs0 : hits X B s = 0 := (Finset.mem_filter.mp hs).2
        rw [hs0]
        ring
      _ = _ := by simp
  have hle : (∑ s ∈ misses X B, (hits X B s - hitMean X B)^2) ≤
      ∑ s : Seed r, (hits X B s - hitMean X B)^2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    intro s hs hn
    exact sq_nonneg _
  rw [hs, sum_hits_variance hr] at hle
  have hbound : ((misses X B).card : ℝ) * (hitMean X B)^2 ≤
      (Fintype.card (Seed r) : ℝ) * hitMean X B := by
    have hz := mul_nonneg (mul_nonneg hN.le hμ.le) hp
    nlinarith
  have hc : ((misses X B).card : ℝ) * hitMean X B ≤
      (Fintype.card (Seed r) : ℝ) := by
    apply le_of_mul_le_mul_right ?_ hμ
    nlinarith [hbound]
  apply (div_le_div_iff₀ hN hμ).2
  simpa using hc

end PathPrinting.Hash
