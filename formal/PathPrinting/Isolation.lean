module

public import PathPrinting.HashHits

@[expose] public section

namespace PathPrinting.Hash

open scoped BigOperators
open Classical

def Good {r : ℕ} (V : Finset (Bits r)) (L : Bits r → Finset (Bits r))
    (bucket : Bits r → Bits r → ℕ) (s : Seed r) : Prop :=
  ∃ x ∈ V, hash s x ∈ L x ∧ ∀ y ∈ V, y ≠ x →
    hash s y ∉ L y ∧ bucket y (hash s y) ≠ bucket x (hash s x)

noncomputable def goodSeeds {r : ℕ} (V : Finset (Bits r)) (L : Bits r → Finset (Bits r))
    (bucket : Bits r → Bits r → ℕ) : Finset (Seed r) :=
  by
    classical
    exact Finset.univ.filter (Good V L bucket)

noncomputable def clash {r : ℕ} (bucket : Bits r → Bits r → ℕ)
    (s : Seed r) (x y : Bits r) : ℝ :=
  if bucket y (hash s y) = bucket x (hash s x) then 1 else 0

noncomputable def penalty {r : ℕ} (V : Finset (Bits r))
    (L : Bits r → Finset (Bits r)) (bucket : Bits r → Bits r → ℕ)
    (s : Seed r) (x : Bits r) : ℝ :=
  ∑ y ∈ V.erase x, (indicator (L y) (hash s y) + clash bucket s x y)

noncomputable def isolationScore {r : ℕ} (V : Finset (Bits r))
    (L : Bits r → Finset (Bits r)) (bucket : Bits r → Bits r → ℕ)
    (s : Seed r) (x : Bits r) : ℝ :=
  indicator (L x) (hash s x) * (1 - penalty V L bucket s x)

lemma indicator_nonneg {r : ℕ} (B : Finset (Bits r)) (v : Bits r) :
    0 ≤ indicator B v := by
  classical
  simp [indicator]; split <;> norm_num

lemma clash_nonneg {r : ℕ} (bucket : Bits r → Bits r → ℕ) (s : Seed r) (x y : Bits r) :
    0 ≤ clash bucket s x y := by
  classical
  simp [clash]; split <;> norm_num

lemma penalty_nonneg {r : ℕ} (V : Finset (Bits r)) (L : Bits r → Finset (Bits r))
    (bucket : Bits r → Bits r → ℕ) (s : Seed r) (x : Bits r) :
    0 ≤ penalty V L bucket s x := by
  classical
  apply Finset.sum_nonneg
  intro y hy
  exact add_nonneg (indicator_nonneg _ _) (clash_nonneg _ _ _ _)

lemma isolationScore_le_one {r : ℕ} (V : Finset (Bits r)) (L : Bits r → Finset (Bits r))
    (bucket : Bits r → Bits r → ℕ) (s : Seed r) (x : Bits r) :
    isolationScore V L bucket s x ≤ 1 := by
  classical
  have hp := penalty_nonneg V L bucket s x
  unfold isolationScore indicator
  split <;> simp_all

lemma isolationScore_nonpos_of_not_good {r : ℕ} (V : Finset (Bits r))
    (L : Bits r → Finset (Bits r)) (bucket : Bits r → Bits r → ℕ)
    (s : Seed r) (x : Bits r) (hx : x ∈ V) (hg : ¬ Good V L bucket s) :
    isolationScore V L bucket s x ≤ 0 := by
  classical
  by_cases hl : hash s x ∈ L x
  · have hb : ∃ y ∈ V, y ≠ x ∧ (hash s y ∈ L y ∨
        bucket y (hash s y) = bucket x (hash s x)) := by
      by_contra hn
      apply hg
      refine ⟨x, hx, hl, ?_⟩
      intro y hy hne
      constructor
      · intro hc
        exact hn ⟨y, hy, hne, Or.inl hc⟩
      · intro hc
        exact hn ⟨y, hy, hne, Or.inr hc⟩
    obtain ⟨y, hy, hne, hc⟩ := hb
    have hy' : y ∈ V.erase x := Finset.mem_erase.mpr ⟨hne, hy⟩
    have ht : 1 ≤ indicator (L y) (hash s y) + clash bucket s x y := by
      rcases hc with hc | hc
      · have : indicator (L y) (hash s y) = 1 := by simp [indicator, hc]
        have := clash_nonneg bucket s x y
        linarith
      · have : clash bucket s x y = 1 := by simp [clash, hc]
        have := indicator_nonneg (L y) (hash s y)
        linarith
    have hs : indicator (L y) (hash s y) + clash bucket s x y ≤ penalty V L bucket s x := by
      apply Finset.single_le_sum (s := V.erase x) ?_ hy'
      intro z hz
      exact add_nonneg (indicator_nonneg _ _) (clash_nonneg _ _ _ _)
    simp only [isolationScore, indicator, ite_eq_left hl, one_mul]
    linarith
  · simp [isolationScore, indicator, hl]

theorem isolation_pointwise {r : ℕ} (V : Finset (Bits r))
    (L : Bits r → Finset (Bits r)) (bucket : Bits r → Bits r → ℕ) (s : Seed r) :
    (∑ x ∈ V, isolationScore V L bucket s x) ≤ if Good V L bucket s then 1 else 0 := by
  classical
  by_cases hg : Good V L bucket s
  · have hg' := hg
    obtain ⟨x, hx, hl, hgood⟩ := hg'
    rw [ite_eq_left hg, Finset.sum_eq_single x]
    · exact isolationScore_le_one V L bucket s x
    · intro y hy hne
      have hn := (hgood y hy hne).1
      simp [isolationScore, indicator, hn]
    · intro hn; exact (hn hx).elim
  · rw [ite_eq_right hg]
    apply Finset.sum_nonpos
    intro x hx
    exact isolationScore_nonpos_of_not_good V L bucket s x hx hg

noncomputable def bucketSet {r : ℕ} (bucket : Bits r → Bits r → ℕ)
    (y : Bits r) (k : ℕ) : Finset (Bits r) :=
  Finset.univ.filter (fun v => bucket y v = k)

lemma indicator_clash_decompose {r : ℕ} (L : Bits r → Finset (Bits r))
    (bucket : Bits r → Bits r → ℕ) (s : Seed r) (x y : Bits r) :
    indicator (L x) (hash s x) * clash bucket s x y =
      ∑ v ∈ L x, indicator {v} (hash s x) * indicator (bucketSet bucket y (bucket x v)) (hash s y) := by
  classical
  by_cases hx : hash s x ∈ L x
  · simp only [indicator, hx, ite_true, one_mul, Finset.mem_singleton,
      bucketSet, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq]
    simp [hx, clash]
  · simp only [indicator, hx, ite_false, zero_mul]
    have he : ∀ v ∈ L x, (if hash s x = v then (1:ℝ) else 0) *
        (if hash s y ∈ bucketSet bucket y (bucket x v) then 1 else 0) = 0 := by
      intro v hv
      have hn : hash s x ≠ v := by intro h; exact hx (h ▸ hv)
      simp [hn]
    simp only [Finset.mem_singleton]
    exact (Finset.sum_eq_zero he).symm

lemma sum_indicator_clash {r : ℕ} (hr : 0 < r) (L : Bits r → Finset (Bits r))
    (bucket : Bits r → Bits r → ℕ) (x y : Bits r) (hxy : x ≠ y) :
    (∑ s : Seed r, indicator (L x) (hash s x) * clash bucket s x y) =
      ∑ v ∈ L x, (Fintype.card (Seed r) : ℝ) * hitRate {v} *
        hitRate (bucketSet bucket y (bucket x v)) := by
  classical
  simp_rw [indicator_clash_decompose L bucket]
  rw [Finset.sum_comm]
  simp_rw [joint_marginal hr x y hxy]

lemma hitRate_nonneg {r : ℕ} (B : Finset (Bits r)) : 0 ≤ hitRate B := by
  unfold hitRate
  positivity

lemma sum_erase_rate_le {r : ℕ} (V : Finset (Bits r))
    (L : Bits r → Finset (Bits r)) (x : Bits r) :
    (∑ y ∈ V.erase x, hitRate (L y)) ≤ ∑ y ∈ V, hitRate (L y) := by
  classical
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
  intro y hy hn
  exact hitRate_nonneg _

lemma sum_clash_bound {r : ℕ} (hr : 0 < r) (V : Finset (Bits r))
    (L : Bits r → Finset (Bits r)) (bucket : Bits r → Bits r → ℕ) (x : Bits r)
    (hb : ∀ k, (∑ y ∈ V, hitRate (bucketSet bucket y k)) ≤ (1:ℝ)/64) :
    (∑ y ∈ V.erase x, ∑ s : Seed r,
      indicator (L x) (hash s x) * clash bucket s x y) ≤
      (Fintype.card (Seed r) : ℝ) * hitRate (L x) * (1/64) := by
  classical
  let N : ℝ := Fintype.card (Seed r)
  let D : ℝ := (2:ℝ)^r
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hn : 0 ≤ N * (1/D) := mul_nonneg hN (div_nonneg (by norm_num) hD.le)
  have he : ∀ y ∈ V.erase x, x ≠ y := by
    intro y hy
    exact (Finset.mem_erase.mp hy).1.symm
  calc
    _ = ∑ y ∈ V.erase x, ∑ v ∈ L x, N * (1/D) *
        hitRate (bucketSet bucket y (bucket x v)) := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [sum_indicator_clash hr L bucket x y (he y hy)]
      apply Finset.sum_congr rfl
      intro v hv
      simp [hitRate, N, D]
    _ = N * (1/D) * ∑ v ∈ L x, ∑ y ∈ V.erase x,
        hitRate (bucketSet bucket y (bucket x v)) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ N * (1/D) * ∑ _v ∈ L x, (1:ℝ)/64 := by
      apply mul_le_mul_of_nonneg_left _ hn
      apply Finset.sum_le_sum
      intro v hv
      exact le_trans (sum_erase_rate_le V (fun y => bucketSet bucket y (bucket x v)) x)
        (hb (bucket x v))
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      change N * (1/D) * ((L x).card * (1/64:ℝ)) = N * ((L x).card / D) * (1/64)
      ring

lemma sum_low_bound {r : ℕ} (hr : 0 < r) (V : Finset (Bits r))
    (L : Bits r → Finset (Bits r)) (x : Bits r)
    (hL : (∑ y ∈ V, hitRate (L y)) ≤ (1:ℝ)/8) :
    (∑ y ∈ V.erase x, ∑ s : Seed r,
      indicator (L x) (hash s x) * indicator (L y) (hash s y)) ≤
      (Fintype.card (Seed r) : ℝ) * hitRate (L x) * (1/8) := by
  classical
  have hn : 0 ≤ (Fintype.card (Seed r) : ℝ) * hitRate (L x) :=
    mul_nonneg (by positivity) (hitRate_nonneg _)
  calc
    _ = ∑ y ∈ V.erase x, (Fintype.card (Seed r) : ℝ) * hitRate (L x) * hitRate (L y) := by
      apply Finset.sum_congr rfl
      intro y hy
      exact joint_marginal hr x y (Finset.mem_erase.mp hy).1.symm (L x) (L y)
    _ = (Fintype.card (Seed r) : ℝ) * hitRate (L x) *
        ∑ y ∈ V.erase x, hitRate (L y) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_trans (sum_erase_rate_le V L x) hL) hn

lemma sum_isolationScore_lower {r : ℕ} (hr : 0 < r) (V : Finset (Bits r))
    (L : Bits r → Finset (Bits r)) (bucket : Bits r → Bits r → ℕ) (x : Bits r)
    (hL : (∑ y ∈ V, hitRate (L y)) ≤ (1:ℝ)/8)
    (hb : ∀ k, (∑ y ∈ V, hitRate (bucketSet bucket y k)) ≤ (1:ℝ)/64) :
    (Fintype.card (Seed r) : ℝ) * hitRate (L x) * (1-1/8-1/64) ≤
      ∑ s : Seed r, isolationScore V L bucket s x := by
  classical
  have hlow := sum_low_bound hr V L x hL
  have hclash := sum_clash_bound hr V L bucket x hb
  have he : (∑ s : Seed r, isolationScore V L bucket s x) =
      (Fintype.card (Seed r) : ℝ) * hitRate (L x) -
      (∑ y ∈ V.erase x, ∑ s : Seed r,
        indicator (L x) (hash s x) * indicator (L y) (hash s y)) -
      (∑ y ∈ V.erase x, ∑ s : Seed r,
        indicator (L x) (hash s x) * clash bucket s x y) := by
    simp only [isolationScore, mul_sub, mul_one, Finset.sum_sub_distrib, marginal hr,
      penalty, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := V.erase x)]
    ring
  rw [he]
  linarith

/-- Disjoint isolated witnesses give the quantitative seed-count lower bound. -/
theorem isolated_seed_count_lower {r : ℕ} (hr : 0 < r) (V : Finset (Bits r))
    (L : Bits r → Finset (Bits r)) (bucket : Bits r → Bits r → ℕ)
    (hL : (∑ y ∈ V, hitRate (L y)) ≤ (1:ℝ)/8)
    (hb : ∀ k, (∑ y ∈ V, hitRate (bucketSet bucket y k)) ≤ (1:ℝ)/64) :
    (Fintype.card (Seed r) : ℝ) * (∑ x ∈ V, hitRate (L x)) * (1-1/8-1/64) ≤
      (goodSeeds V L bucket).card := by
  classical
  have hsum : (∑ x ∈ V, (Fintype.card (Seed r) : ℝ) * hitRate (L x) * (1-1/8-1/64)) ≤
      ∑ s : Seed r, if Good V L bucket s then 1 else 0 := by
    calc
      _ ≤ ∑ x ∈ V, ∑ s : Seed r, isolationScore V L bucket s x := by
        apply Finset.sum_le_sum
        intro x hx
        exact sum_isolationScore_lower hr V L bucket x hL hb
      _ = ∑ s : Seed r, ∑ x ∈ V, isolationScore V L bucket s x := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum (fun s hs => isolation_pointwise V L bucket s)
  have he : (∑ s : Seed r, if Good V L bucket s then (1:ℝ) else 0) =
      ((goodSeeds V L bucket).card : ℝ) := by
    simp [goodSeeds]
  rw [he] at hsum
  simpa only [Finset.mul_sum, Finset.sum_mul] using hsum

/-- A uniformly sampled seed has an isolated eligible witness with probability at least 1/20.
The rate bounds are finite-grid hypotheses; no expander walk or score arithmetic is assumed. -/
theorem isolated_seed_fraction {r : ℕ} (hr : 0 < r) (V : Finset (Bits r))
    (L : Bits r → Finset (Bits r)) (bucket : Bits r → Bits r → ℕ)
    (hmin : (1:ℝ)/16 ≤ ∑ x ∈ V, hitRate (L x))
    (hL : (∑ x ∈ V, hitRate (L x)) ≤ (1:ℝ)/8)
    (hb : ∀ k, (∑ y ∈ V, hitRate (bucketSet bucket y k)) ≤ (1:ℝ)/64) :
    (1:ℝ)/20 ≤ ((goodSeeds V L bucket).card : ℝ) / (Fintype.card (Seed r) : ℝ) := by
  have hN : (0:ℝ) < Fintype.card (Seed r) := by
    rw [seed_count_real r hr]
    positivity
  have hcount := isolated_seed_count_lower hr V L bucket hL hb
  have hlower := mul_le_mul_of_nonneg_left hmin hN.le
  apply (le_div_iff₀ hN).2
  nlinarith

end PathPrinting.Hash
