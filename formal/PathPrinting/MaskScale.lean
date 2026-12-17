module

public import PathPrinting.MaskDyadic

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Thin

/-- Dyadic layer parameters from a single mask with exactly `e+e` seed bits. -/
theorem mask_scale {I : Type} {m d g u k e : ℕ}
    (idx : I × Fin d → ℕ) (hi : Function.Injective idx) (hm : ∀ i, idx i < 2^m)
    (hd : 1 ≤ d) (hg : d+1 ≤ g) (hk : 1 ≤ k) (hu : 1 ≤ u)
    (he : m+g+2*k*(g+1)+u*k ≤ e) :
    ∃ b : (Fin (e+e) → Bool) → I → Bool,
      Layer b (1-(1/2:ℝ)^d+1/2^g) (2/2^g) (2/(2:ℝ)^(u*k)) (2^g*k^2*2^u) := by
  have huk : 1 ≤ u*k := by simpa only [one_mul] using Nat.mul_le_mul hu hk
  have hr : e ≠ 0 := by omega
  obtain ⟨b,hb⟩ := mask_exists hr idx hi hm
  exact ⟨b,hb.dyadic hd hg hk he⟩

end PathPrinting.Blocks.Thin
