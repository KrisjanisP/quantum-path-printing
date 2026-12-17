module

public import PathPrinting.RemovedEnergy

@[expose] public section
noncomputable section
namespace PathPrinting.Flow
open scoped BigOperators
variable {V E : Type*} [Fintype E] {N : Net V E} {x y v : V} {e : E}
  {f g h : E → ℝ} {p q r : V → ℝ}

theorem Deleted.coordinate (hf : Deleted N x y e f p) (hg : Deleted N x v e g q)
    (hh : Deleted N y v e h r) :
    2 * (p x - p v) = energy f + energy g - energy h := by
  have hd : Deleted N y v e (fun i => g i - f i) (fun z => q z - p z) := by
    refine ⟨?_, by simp [hg.2.1, hf.2.1], ?_⟩
    · intro u
      simp only [sub_mul, Finset.sum_sub_distrib, hg.1 u, hf.1 u]
      ring
    · intro i hi
      dsimp only
      rw [hg.2.2 i hi, hf.2.2 i hi]
      simp only [grad]
      ring
  have he := le_antisymm (hd.le hh.1 hh.2.1) (hh.le hd.1 hd.2.1)
  have hc : ∑ i, g i * f i = p x - p v := by
    rw [deleted_pairing hf g hg.2.1, hg.1 p]
  have he' : energy (fun i => g i - f i) =
      energy g + energy f - 2 * (∑ i, g i * f i) := by
    unfold energy
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  linarith

theorem Deleted.side (hf : Deleted N x y e f p) {a b : V}
    (hg : UnitFlow N a b g) (h0 : g e = 0) : |p a - p b| ≤ energy g := by
  obtain ⟨t,s,hd,hle⟩ := minimize_away e hg h0
  have hrec : p a - p b = s x - s y := by
    have h₁ := deleted_pairing hf t hd.2.1
    have h₂ := deleted_pairing hd f hf.2.1
    rw [hd.1 p] at h₁
    rw [hf.1 s] at h₂
    have hcomm : (∑ i, t i * f i) = ∑ i, f i * t i := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    linarith
  have hcon : ∀ i, f i ≠ 0 → t i = grad N s i := by
    intro i hi
    by_cases hie : i = e
    · subst i
      exact (hi hf.2.1).elim
    · exact hd.2.2 i hie
  rw [hrec]
  exact (potential_abs_le hd.1 hf.1 (deleted_active hd) hcon).trans
    ((deleted_energy hd).symm.trans_le hle)

end PathPrinting.Flow
