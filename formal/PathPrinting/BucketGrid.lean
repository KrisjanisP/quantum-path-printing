module

public import PathPrinting.Isolation
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace PathPrinting.Hash

open scoped BigOperators
open Classical

def gridMass {r : ℕ} (S : Finset (Bits r)) (c : Bits r → ℕ) : ℕ :=
  ∑ x ∈ S, c x

noncomputable def gridEligible {r : ℕ} (F : Finset (Bits r)) (c : Bits r → ℕ)
    (rank : Bits r ≃ Fin (2^r)) (t : ℕ) (x : Bits r) : Finset (Bits r) :=
  if x ∈ F then Finset.univ.filter (fun v => (rank v).val < t*c x) else ∅

def gridBucket {r : ℕ} (c : Bits r → ℕ) (rank : Bits r ≃ Fin (2^r))
    (w : ℕ) (x v : Bits r) : ℕ :=
  (rank v).val / (w*c x)

lemma gridEligible_card {r : ℕ} (F : Finset (Bits r)) (c : Bits r → ℕ)
    (rank : Bits r ≃ Fin (2^r)) (t : ℕ) (x : Bits r) (hx : x ∈ F)
    (hbound : t*c x ≤ 2^r) : (gridEligible F c rank t x).card = t*c x := by
  classical
  rw [gridEligible, ite_eq_left hx]
  calc
    _ = (Finset.range (t*c x)).card := by
      apply Finset.card_bij (fun v _ => (rank v).val)
      · intro v hv
        simpa using (Finset.mem_filter.mp hv).2
      · intro v hv u hu he
        exact rank.injective (Fin.ext he)
      · intro n hn
        have hlt : n < 2^r := lt_of_lt_of_le (Finset.mem_range.mp hn) hbound
        refine ⟨rank.symm ⟨n,hlt⟩, ?_, ?_⟩
        · simp [Finset.mem_filter, Finset.mem_range.mp hn]
        · simp
    _ = _ := Finset.card_range _

lemma gridEligible_card_of_scale {r : ℕ} (F : Finset (Bits r)) (c : Bits r → ℕ)
    (rank : Bits r ≃ Fin (2^r)) (t : ℕ) (x : Bits r) (hx : x ∈ F)
    (hsmall : 8*t*gridMass F c ≤ 2^r) : (gridEligible F c rank t x).card = t*c x := by
  have hc : c x ≤ gridMass F c := by
    apply Finset.single_le_sum (s := F) (fun _ _ => Nat.zero_le _) hx
  have hm := Nat.mul_le_mul_left t hc
  apply gridEligible_card F c rank t x hx
  nlinarith

lemma gridBucket_card_le {r : ℕ} (c : Bits r → ℕ)
    (rank : Bits r ≃ Fin (2^r)) (w : ℕ) (x : Bits r) (hw : 0 < w*c x) (k : ℕ) :
    (bucketSet (gridBucket c rank w) x k).card ≤ w*c x := by
  classical
  have hcard : (bucketSet (gridBucket c rank w) x k).card ≤
      (Finset.Ico (k*(w*c x)) ((k+1)*(w*c x))).card := by
    apply Finset.card_le_card_of_injOn (fun v => (rank v).val)
    · intro v hv
      change v ∈ bucketSet (gridBucket c rank w) x k at hv
      have he : (rank v).val / (w*c x) = k := by
        change v ∈ Finset.univ.filter (fun v => (rank v).val / (w*c x) = k) at hv
        exact (Finset.mem_filter.mp hv).2
      apply Finset.mem_Ico.mpr
      constructor
      · have := Nat.div_mul_le_self (rank v).val (w*c x)
        simpa [he] using this
      · apply (Nat.div_lt_iff_lt_mul hw).mp
        rw [he]
        omega
    · intro v hv u hu he
      exact rank.injective (Fin.ext he)
  simpa [Nat.card_Ico, Nat.add_mul] using hcard

lemma gridEligible_sum_rate {r : ℕ} (V F : Finset (Bits r)) (hFV : F ⊆ V)
    (c : Bits r → ℕ) (rank : Bits r ≃ Fin (2^r)) (t : ℕ)
    (hsmall : 8*t*gridMass F c ≤ 2^r) :
    (∑ x ∈ V, hitRate (gridEligible F c rank t x)) =
      ((t*gridMass F c : ℕ) : ℝ) / (2:ℝ)^r := by
  classical
  have hbound : ∀ x ∈ F, t*c x ≤ 2^r := by
    intro x hx
    have hc : c x ≤ gridMass F c := by
      apply Finset.single_le_sum (s := F) (fun _ _ => Nat.zero_le _) hx
    have hm := Nat.mul_le_mul_left t hc
    nlinarith
  have he : (∑ x ∈ V, hitRate (gridEligible F c rank t x)) =
      ∑ x ∈ F, hitRate (gridEligible F c rank t x) := by
    symm
    apply Finset.sum_subset hFV
    intro x hx hnx
    simp [gridEligible, hnx, hitRate]
  rw [he]
  calc
    _ = ∑ x ∈ F, ((t*c x : ℕ) : ℝ) / (2:ℝ)^r := by
      apply Finset.sum_congr rfl
      intro x hx
      simp only [hitRate, gridEligible_card F c rank t x hx (hbound x hx)]
    _ = _ := by
      rw [← Finset.sum_div]
      simp only [gridMass, Nat.cast_mul, Nat.cast_sum, Finset.mul_sum]

lemma gridBucket_sum_rate_le {r : ℕ} (V : Finset (Bits r)) (c : Bits r → ℕ)
    (rank : Bits r ≃ Fin (2^r)) (w : ℕ) (hw : 0 < w)
    (hc : ∀ x ∈ V, 0 < c x) (k : ℕ) :
    (∑ x ∈ V, hitRate (bucketSet (gridBucket c rank w) x k)) ≤
      ((w*gridMass V c : ℕ) : ℝ) / (2:ℝ)^r := by
  classical
  calc
    _ ≤ ∑ x ∈ V, ((w*c x : ℕ) : ℝ) / (2:ℝ)^r := by
      apply Finset.sum_le_sum
      intro x hx
      unfold hitRate
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast gridBucket_card_le c rank w x (Nat.mul_pos hw (hc x hx)) k
    _ = _ := by
      rw [← Finset.sum_div]
      simp only [gridMass, Nat.cast_mul, Nat.cast_sum, Finset.mul_sum]

theorem grid_isolated_seed_fraction {r : ℕ} (hr : 0 < r)
    (V F : Finset (Bits r)) (hFV : F ⊆ V) (c : Bits r → ℕ)
    (hc : ∀ x ∈ V, 0 < c x) (rank : Bits r ≃ Fin (2^r))
    (t w : ℕ) (_ht : 0 < t) (hw : 0 < w)
    (hbig : 2^r ≤ 16*t*gridMass F c)
    (hsmall : 8*t*gridMass F c ≤ 2^r)
    (hbucket : 64*w*gridMass V c ≤ 2^r) :
    (1:ℝ)/20 ≤ ((goodSeeds V (gridEligible F c rank t) (gridBucket c rank w)).card : ℝ) /
      (Fintype.card (Seed r) : ℝ) := by
  classical
  have hD : (0:ℝ) < (2:ℝ)^r := by positivity
  have hs := gridEligible_sum_rate V F hFV c rank t hsmall
  have hmin : (1:ℝ)/16 ≤ ∑ x ∈ V, hitRate (gridEligible F c rank t x) := by
    rw [hs, le_div_iff₀ hD]
    have hb' : (2:ℝ)^r ≤ 16*t*gridMass F c := by exact_mod_cast hbig
    push_cast
    nlinarith
  have hmax : (∑ x ∈ V, hitRate (gridEligible F c rank t x)) ≤ (1:ℝ)/8 := by
    rw [hs, div_le_iff₀ hD]
    have hb' : (8:ℝ)*t*gridMass F c ≤ (2:ℝ)^r := by exact_mod_cast hsmall
    push_cast
    nlinarith
  have hb : ∀ k, (∑ y ∈ V, hitRate (bucketSet (gridBucket c rank w) y k)) ≤ (1:ℝ)/64 := by
    intro k
    apply le_trans (gridBucket_sum_rate_le V c rank w hw hc k)
    rw [div_le_iff₀ hD]
    have hb' : (64:ℝ)*w*gridMass V c ≤ (2:ℝ)^r := by exact_mod_cast hbucket
    push_cast
    nlinarith
  exact isolated_seed_fraction hr V (gridEligible F c rank t) (gridBucket c rank w) hmin hmax hb

/-- A good seed has a strict weighted minimum in F and an isolated bucket in V. -/
theorem grid_good_strict_min {r : ℕ} (V F : Finset (Bits r)) (hFV : F ⊆ V)
    (c : Bits r → ℕ) (hc : ∀ x ∈ V, 0 < c x)
    (rank : Bits r ≃ Fin (2^r)) (t w : ℕ) (_hw : 0 < w) (s : Seed r)
    (hg : Good V (gridEligible F c rank t) (gridBucket c rank w) s) :
    ∃ x ∈ F, (rank (hash s x)).val < t*c x ∧
      (∀ y ∈ F, y ≠ x → (rank (hash s x)).val * c y < (rank (hash s y)).val * c x) ∧
      (∀ y ∈ V, y ≠ x → gridBucket c rank w y (hash s y) ≠ gridBucket c rank w x (hash s x)) ∧
      gridBucket c rank w x (hash s x) * w < t := by
  classical
  obtain ⟨x, hxV, hxL, hother⟩ := hg
  have hxF : x ∈ F := by
    by_contra h
    simp [gridEligible, h] at hxL
  have hxlt : (rank (hash s x)).val < t*c x := by
    have := hxL
    simp only [gridEligible, ite_eq_left hxF, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  refine ⟨x, hxF, hxlt, ?_, ?_, ?_⟩
  · intro y hyF hyx
    have hyV : y ∈ V := hFV hyF
    have hyL := (hother y hyV hyx).1
    have hylower : t*c y ≤ (rank (hash s y)).val := by
      by_contra hn
      have hylt : (rank (hash s y)).val < t*c y := by omega
      apply hyL
      simp [gridEligible, hyF, hylt]
    have h1 := Nat.mul_lt_mul_of_pos_right hxlt (hc y hyV)
    have h2 := Nat.mul_le_mul_right (c x) hylower
    nlinarith
  · intro y hy hne
    exact (hother y hy hne).2
  · have hl := Nat.div_mul_le_self (rank (hash s x)).val (w*c x)
    have hlt : gridBucket c rank w x (hash s x) * w * c x < t*c x := by
      simp only [gridBucket]
      nlinarith
    exact (Nat.mul_lt_mul_right (hc x hxV)).mp hlt

/-- The optional paper bound follows from a grid-scale upper estimate U. -/
theorem grid_bucket_index_bound {r : ℕ} (F : Finset (Bits r)) (c : Bits r → ℕ)
    (t w k U : ℕ) (hw : 0 < w) (hkw : k*w < t)
    (hsmall : 8*t*gridMass F c ≤ 2^r) (hscale : 2^r ≤ 128*w*U) :
    k*gridMass F c ≤ 16*U := by
  have hm := Nat.mul_le_mul_right (gridMass F c) (Nat.le_of_lt hkw)
  have hcancel : (k*gridMass F c)*w ≤ (16*U)*w := by nlinarith
  exact Nat.le_of_mul_le_mul_right hcancel hw

end PathPrinting.Hash
