module

public import PathPrinting.HashWalk
public import PathPrinting.Stride

@[expose] public section
noncomputable section
namespace PathPrinting.SeedWalk

open Hash MeasureTheory ProbabilityTheory

def trials (b : ℕ) := 4000000*b+1

theorem miss_all {u r z : ℕ} (e : Torus u ≃ Seed r × Bits z) (b : ℕ)
    [MeasurableSpace (Coins u 1 (trials b))]
    [MeasurableSingletonClass (Coins u 1 (trials b))]
    (B : Finset (Seed r)) (hb : density B ≤ 19/20) :
    (uniformOn (Set.univ : Set (Coins u 1 (trials b)))).real
      {w | ∀ i, seeds e w i ∈ B} ≤ 1/(2:ℝ)^b := by
  classical
  let p := density B
  let t := p + (1-p)*rate
  have hp0 : 0 ≤ p := density_nonneg B
  have hp1 : p ≤ 1 := by dsimp [p]; linarith
  have ht0 : 0 ≤ t := add_nonneg hp0 (mul_nonneg (sub_nonneg.mpr hp1) rate_range.1)
  have ht : t ≤ 1 - 1/4000000 := by
    dsimp [t, p] at *
    dsimp [rate]
    linarith
  have hh : t^4000000 ≤ 1/2 := by
    apply half_after t ht0 4000000 (by decide)
    nlinarith
  have hpow : t^(4000000*b) ≤ (1/2:ℝ)^b := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg ht0 _) hh b
  have hset : {w : Coins u 1 (trials b) | ∀ i, seeds e w i ∈ B} =
      {w | (Finset.univ : Finset (Fin (trials b))) ⊆ fails e w B} := by
    ext w
    simp [fails, Finset.subset_iff]
  rw [hset]
  have h := seed_hits (stride := 1) (L := trials b) e B
    (Finset.univ : Finset (Fin (trials b)))
    (by rw [Finset.card_univ, Fintype.card_fin]; unfold trials; omega)
  have h' : (uniformOn (Set.univ : Set (Coins u 1 (trials b)))).real
      {w | (Finset.univ : Finset (Fin (trials b))) ⊆ fails e w B} ≤
      p * t^(4000000*b) := by
    rw [Finset.card_univ, Fintype.card_fin] at h
    simpa [p, t, trials] using h
  calc
    _ ≤ p * t^(4000000*b) := h'
    _ ≤ t^(4000000*b) := mul_le_of_le_one_left (pow_nonneg ht0 _) hp1
    _ ≤ (1/2:ℝ)^b := hpow
    _ = 1/(2:ℝ)^b := by rw [div_pow]; simp

end PathPrinting.SeedWalk
