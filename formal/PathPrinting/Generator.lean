module

public import PathPrinting.Chords

@[expose] public section
noncomputable section
namespace PathPrinting.SeedWalk

variable {u : ℕ}

theorem shift_zero (v : Torus u → ℝ) (p : Torus u) :
    spectrum (shift v 0) p = (ZMod.stdAddChar p.1 - 1) * spectrum v p := by
  rw [spectrum_shift]
  have h : (∑ x, (v x : ℂ) * mode p (forward u 0 x)) =
      ZMod.stdAddChar p.1 * spectrum v p := by
    rw [spectrum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    have he : p.1 * (x.1 + 1) + p.2 * x.2 =
        p.1 + (p.1 * x.1 + p.2 * x.2) := by ring
    change (v x : ℂ) * ZMod.stdAddChar (p.1 * (x.1 + 1) + p.2 * x.2) =
      ZMod.stdAddChar p.1 * ((v x : ℂ) * ZMod.stdAddChar (p.1 * x.1 + p.2 * x.2))
    rw [he, AddChar.map_add_eq_mul]
    ring
  rw [h]
  ring

theorem shift_one (v : Torus u → ℝ) (p : Torus u) :
    spectrum (shift v 1) p = (ZMod.stdAddChar p.2 - 1) * spectrum v p := by
  rw [spectrum_shift]
  have h : (∑ x, (v x : ℂ) * mode p (forward u 1 x)) =
      ZMod.stdAddChar p.2 * spectrum v p := by
    rw [spectrum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    have he : p.1 * x.1 + p.2 * (x.2 + 1) =
        p.2 + (p.1 * x.1 + p.2 * x.2) := by ring
    change (v x : ℂ) * ZMod.stdAddChar (p.1 * x.1 + p.2 * (x.2 + 1)) =
      ZMod.stdAddChar p.2 * ((v x : ℂ) * ZMod.stdAddChar (p.1 * x.1 + p.2 * x.2))
    rw [he, AddChar.map_add_eq_mul]
    ring
  rw [h]
  ring

theorem shift_two (v : Torus u → ℝ) (p : Torus u) :
    spectrum (shift v 2) p = spectrum v (skew 1 p) - spectrum v p := by
  rw [spectrum_shift]
  congr 1
  unfold spectrum
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  change ZMod.stdAddChar (p.1 * (x.1 + x.2) + p.2 * x.2) =
    ZMod.stdAddChar (p.1 * x.1 + (p.2 + 1 • p.1) * x.2)
  simp only [one_smul]
  congr 1
  ring

theorem shift_three (v : Torus u → ℝ) (p : Torus u) :
    spectrum (shift v 3) p = spectrum v (skew 1 p.swap).swap - spectrum v p := by
  rw [spectrum_shift]
  congr 1
  unfold spectrum
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  change ZMod.stdAddChar (p.1 * x.1 + p.2 * (x.2 + x.1)) =
    ZMod.stdAddChar ((p.1 + 1 • p.2) * x.1 + p.2 * x.2)
  simp only [one_smul]
  congr 1
  ring

end PathPrinting.SeedWalk
