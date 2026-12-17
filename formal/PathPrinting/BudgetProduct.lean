module

public import PathPrinting.Profiles

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open SimpleGraph Locality

theorem product_energy {V : Type} [Fintype V] (G : SimpleGraph V) (q f : V → ℝ)
    (hq : ∀ v, q v ∈ Set.Icc (0:ℝ) 1) (hf : ∀ v, f v ∈ Set.Icc (0:ℝ) 1) :
    PathEnergy.energy G (fun v => q v*f v) ≤
      2*PathEnergy.energy G q + 2*PathEnergy.energy G f := by
  classical
  unfold PathEnergy.energy
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e _
  induction e using Sym2.ind with | _ a b =>
    simp only [PathEnergy.dropSq_mk]
    have hq2 : (q a)^2 ≤ 1 := by nlinarith [(hq a).1, (hq a).2, sq_nonneg (q a - 1)]
    have hf2 : (f b)^2 ≤ 1 := by nlinarith [(hf b).1, (hf b).2, sq_nonneg (f b - 1)]
    have h1 := mul_nonneg (sub_nonneg.mpr hq2) (sq_nonneg (f a - f b))
    have h2 := mul_nonneg (sub_nonneg.mpr hf2) (sq_nonneg (q a - q b))
    have h3 := sq_nonneg (q a * (f a - f b) - f b * (q a - q b))
    nlinarith

theorem product_mass {V ι : Type} [Fintype V] (s : Finset ι) (c q : V → ℝ)
    (f : ι → V → ℝ) {C : ℝ} (hc : ∀ v, 0 ≤ c v)
    (h : ∀ v, ∑ i ∈ s, (f i v)^2 ≤ C) :
    ∑ i ∈ s, OnePin.normSq c (fun v => q v*f i v) ≤ C*OnePin.normSq c q := by
  classical
  unfold OnePin.normSq
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  calc
    _ = (c v * (q v)^2) * (∑ i ∈ s, (f i v)^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ (c v * (q v)^2) * C :=
      mul_le_mul_of_nonneg_left (h v) (mul_nonneg (hc v) (sq_nonneg _))
    _ = C * (c v * (q v)^2) := by ring

end PathPrinting.Electrical
