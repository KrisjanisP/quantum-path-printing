module

public import PathPrinting.OneDeletion

@[expose] public section

noncomputable section
namespace PathPrinting.Flow
open scoped BigOperators
variable {V E : Type*} [Fintype E] {N : Net V E} {x y : V}
  {e f : E} {a b F : E → ℝ} {d z : ℝ}

theorem common_avoidance (ha : UnitFlow N x y a) (hb : UnitFlow N x y b)
    (hae : energy a = d) (hbe : energy b = d) (haf : a f = 0) (hbf : b f = 0)
    (hmin : ∀ t, UnitFlow N x y t → t f = 0 → d-z ≤ energy t) :
    energy (fun i => a i - b i) ≤ 4*z := by
  let m : E → ℝ := fun i => (a i + b i) / 2
  have hm : UnitFlow N x y m := by
    intro p
    change (∑ i, ((a i + b i) / 2) * grad N p i) = _
    calc
      _ = ((∑ i, a i * grad N p i) + (∑ i, b i * grad N p i)) / 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [ha p, hb p]; ring
  have hmf : m f = 0 := by simp [m, haf, hbf]
  have hbound := hmin m hm hmf
  have hid : 4 * energy m + energy (fun i => a i - b i) =
      2 * energy a + 2 * energy b := by
    simp only [energy, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [m]
    ring
  linarith

theorem cancel_step (hF : Electric N x y F) (ha : UnitFlow N x y a)
    (hb : UnitFlow N x y b) (hae : a e = 1 ∨ a e = -1) (hbe : b e = 0) :
    ∃ t, UnitFlow N x y t ∧ t e = 0 ∧
      energy t ≤ energy F + energy (fun i => a i - b i) := by
  let c : ℝ := F e * a e
  let t : E → ℝ := fun i => F i - c * (a i - b i)
  have ht : UnitFlow N x y t := by
    intro p
    change (∑ i, (F i - c * (a i - b i)) * grad N p i) = _
    calc
      _ = (∑ i, F i * grad N p i) -
          c * ((∑ i, a i * grad N p i) - (∑ i, b i * grad N p i)) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [hF.1 p, ha p, hb p]; ring
  have hte : t e = 0 := by
    dsimp [t, c]
    rcases hae with h | h <;> rw [h, hbe] <;> ring
  have hc : c^2 ≤ 1 := by
    have h := abs_le.mp (electric_current_abs_le_one hF e)
    dsimp [c]
    rcases hae with h' | h' <;> rw [h'] <;> nlinarith
  have hid : energy (fun i => t i - F i) =
      c^2 * energy (fun i => a i - b i) := by
    simp only [energy, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [t]
    ring
  have hr := residual_identity hF ht
  have hn := energy_nonneg (fun i => a i - b i)
  have hmul := mul_nonneg (sub_nonneg.mpr hc) hn
  refine ⟨t, ht, hte, ?_⟩
  rw [hid] at hr
  nlinarith

end PathPrinting.Flow
