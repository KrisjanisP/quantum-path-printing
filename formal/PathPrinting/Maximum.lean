module

public import PathPrinting.Excess
public import PathPrinting.Pinned
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

noncomputable section

namespace PathPrinting.Locality

open scoped BigOperators
open SimpleGraph PathEnergy

variable {V ι : Type*} [Fintype V]

theorem pinned_sum (G : SimpleGraph V) (S : Set V)
    (hS : ∀ v, ∃ x ∈ S, G.Reachable x v)
    (s : Finset ι) (f : ι → V → ℝ) (C : ℝ)
    (hmin : ∀ i ∈ s, PinnedMin G S (f i))
    (hC : ∀ v ∈ S, (∑ i ∈ s, f i v) ≤ C) :
    ∀ v, (∑ i ∈ s, f i v) ≤ C := by
  classical
  by_cases hs : s.Nonempty
  · let d : V → ℝ := fun v => max 0 ((∑ i ∈ s, f i v) - C) / (s.card : ℝ)
    have hn : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
    have hzero : ∀ v ∈ S, d v = 0 := by
      intro v hv
      simp [d, max_eq_left (sub_nonpos.mpr (hC v hv))]
    have hsum : (∑ i ∈ s, energy G (f i)) ≤
        ∑ i ∈ s, energy G (fun v => f i v - d v) := by
      apply Finset.sum_le_sum
      intro i hi
      apply hmin i hi
      intro v hv
      simp [hzero v hv]
    have he := excess_energy G s hs f C d (fun _ => rfl)
    have hz : energy G d = 0 := by
      have hp := energy_nonneg G d
      nlinarith
    intro v
    obtain ⟨x, hx, hr⟩ := hS v
    obtain ⟨w⟩ := hr
    have hw := walk_bound G d w.bypass w.bypass_isPath
    rw [hz, mul_zero] at hw
    have hdv : d v = 0 := by
      have hx0 := hzero x hx
      nlinarith [sq_nonneg (d x - d v)]
    have : max 0 ((∑ i ∈ s, f i v) - C) = 0 := by
      have hd' := hdv
      dsimp [d] at hd'
      exact (div_eq_zero_iff).mp hd' |>.resolve_right (ne_of_gt hn)
    have hh := le_max_right (0 : ℝ) ((∑ i ∈ s, f i v) - C)
    linarith
  · intro v
    obtain ⟨x, hx, _⟩ := hS v
    have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    simpa [hempty] using hC x hx

end PathPrinting.Locality
