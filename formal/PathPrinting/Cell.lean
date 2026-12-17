module

public import PathPrinting.Promise
public import PathPrinting.Calibration

@[expose] public section
noncomputable section

namespace PathPrinting.Locality
open SimpleGraph PathEnergy GraphFlow
open scoped BigOperators

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {x z : V}

theorem cell_voltage {d R : ℝ} (hd : 0 < d) (hr : 4*d ≤ R)
    (h : ResistanceGE G x z R) :
    ∃ f : V → ℝ, (∀ v, f v ∈ Set.Icc (0:ℝ) 1) ∧ f x = 1 ∧
      energy G f ≤ 4/R ∧ ∀ ⦃v : V⦄ (w : G.Walk z v),
        w.IsPath → (w.length : ℝ) ≤ d → f v = 0 := by
  classical
  obtain ⟨u, hu, he⟩ := h
  have hR : 0 < R := by linarith
  have hen : 0 ≤ energy G u := energy_nonneg G u
  let f : V → ℝ := fun v => Calibration.clip (2*(u v - u z)-1)
  have hef : energy G f ≤ 4 * energy G u := by
    unfold energy
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e _
    induction e using Sym2.ind with | _ a b =>
      simp only [dropSq_mk]
      have hc := Calibration.clip_sq_sub (2*(u a-u z)-1) (2*(u b-u z)-1)
      dsimp [f]
      nlinarith
  refine ⟨f, fun v => Calibration.clip_mem _, ?_, ?_, ?_⟩
  · dsimp [f]
    have : 2 * (u x - u z) - 1 = 1 := by linarith
    rw [this, Calibration.clip_one]
  · have hb : energy G u ≤ 1 / R := (le_div_iff₀ hR).2 (by nlinarith)
    calc
      energy G f ≤ 4 * energy G u := hef
      _ ≤ 4 * (1 / R) := mul_le_mul_of_nonneg_left hb (by norm_num)
      _ = 4 / R := by ring
  · intro v w hw hl
    have hb : (u z - u v)^2 ≤ d * energy G u :=
      (walk_bound G u w hw).trans (mul_le_mul_of_nonneg_right hl hen)
    have hquarter : d * energy G u ≤ 1/4 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hr) hen]
    have hv : 2*(u v-u z)-1 ≤ 0 := by nlinarith [sq_nonneg (u z - u v + 1/2)]
    dsimp [f, Calibration.clip]
    simp [max_eq_left hv]

end PathPrinting.Locality
