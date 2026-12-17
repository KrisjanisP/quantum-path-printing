module

public import PathPrinting.MixEnergy

@[expose] public section
noncomputable section
namespace PathPrinting.Comparison

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def layer (b m k : ℕ) (U : H →L[ℝ] H) :
    (Fin (2^b) → H) →ₗ[ℝ] (Fin (2^b) → H) where
  toFun x := spread b (switch m k U (spread b x))
  map_add' x y := by
    have hs (a d : Fin (2^b) → H) : spread b (a + d) = spread b a + spread b d := by
      ext i
      simp [spread, smul_add, Finset.sum_add_distrib]
    have ht (a d : Fin (2^b) → H) : switch m k U (a + d) = switch m k U a + switch m k U d := by
      ext i
      by_cases h : i.val < m <;> simp [switch, h]
    rw [hs, ht, hs]
  map_smul' c x := by
    have hs (a : Fin (2^b) → H) : spread b (c • a) = c • spread b a := by
      ext i
      simp only [spread, Pi.smul_apply, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      exact smul_comm _ _ _
    have ht (a : Fin (2^b) → H) : switch m k U (c • a) = c • switch m k U a := by
      ext i
      by_cases h : i.val < m <;> simp [switch, h]
    change spread b (switch m k U (spread b (c • x))) = c • spread b (switch m k U (spread b x))
    rw [hs, ht, hs]

theorem layer_energy (b m k : ℕ) (U : H →L[ℝ] H)
    (hu : ∀ v, ‖U v‖ = ‖v‖) (x : Fin (2^b) → H) :
    (∑ j, ‖layer b m k U x j‖^2) = ∑ j, ‖x j‖^2 := by
  change (∑ j, ‖spread b (switch m k U (spread b x)) j‖^2) = _
  rw [spread_energy, switch_energy m k U hu, spread_energy]

theorem layer_apply (b m k : ℕ) (U : H →L[ℝ] H)
    (x : Fin (2^b) → H →L[ℝ] H) (v : H) (j : Fin (2^b)) :
    layer b m k U (fun i => x i v) j =
      mix (hadamard b) (gate m k U (mix (hadamard b) x)) j v := by
  change spread b (switch m k U (spread b (fun i => x i v))) j = _
  have h : switch m k U (spread b (fun i => x i v)) =
      fun i => gate m k U (mix (hadamard b) x) i v := by
    have hs : spread b (fun i => x i v) = fun i => mix (hadamard b) x i v := by
      funext i
      exact spread_apply b x v i
    rw [hs]
    funext i
    exact switch_apply m k U (mix (hadamard b) x) v i
  rw [h, spread_apply]

end PathPrinting.Comparison
