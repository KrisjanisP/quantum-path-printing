module

public import PathPrinting.MixEnergy

@[expose] public section
noncomputable section
namespace PathPrinting.Comparison

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem flagged_energy {n : ℕ} [NeZero n] (x : Fin n → H →L[ℝ] H) (v : H) :
    (∑ j, ‖flagged x true j v‖^2) + (∑ j, ‖flagged x false j v‖^2) =
      ∑ j, ‖x j v‖^2 := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = 0 <;> simp [flagged,hj]

theorem split_flags (k : ℕ) (g : (Fin (k+1) → Bool) → ℝ) :
    (∑ f, g f) = (∑ f : Fin k → Bool, g (Fin.cons true f)) +
      ∑ f : Fin k → Bool, g (Fin.cons false f) := by
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Bool)).sum_comp g,
    Fintype.sum_prod_type, Fintype.sum_bool]
  rfl

/-- In the raised branch exactly one tail of flags contributes. Including
every tail with the same amplitude would spuriously multiply the lost mass. -/
private theorem frozen_energy (k n : ℕ) (x : Fin n → H →L[ℝ] H) (v : H) :
    (∑ f : Fin k → Bool, ∑ j, ‖(if ∀ i, f i = false then x j else 0) v‖^2) =
      ∑ j, ‖x j v‖^2 := by
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp
  · intro f _ hf
    have h : ¬∀ i, f i = false := fun h => hf (funext h)
    simp [h]
  · simp

/-- Sum over all the flags and the one shared comparison register.
The input can already contain comparison amplitudes. -/
theorem run_energy (b k : ℕ) (z : ℝ) (U : H →L[ℝ] H) (hu : ∀ v, ‖U v‖ = ‖v‖)
    (x : Fin (2^b) → H →L[ℝ] H) (v : H) :
    (∑ f, ∑ j, ‖run b z U (hadamard b) k x f j v‖^2) = ∑ j, ‖x j v‖^2 := by
  induction k generalizing x with
  | zero => simp [run]
  | succ k ih =>
    rw [split_flags]
    simp only [run, Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true, ↓reduceIte]
    rw [frozen_energy, ih, flagged_energy, mix_energy, gate_energy _ _ _ hu, mix_energy]

theorem blank_energy (b k : ℕ) (z : ℝ) (U : H →L[ℝ] H) (hu : ∀ v, ‖U v‖ = ‖v‖)
    (v : H) : (∑ f, ∑ j, ‖run b z U (hadamard b) k blank f j v‖^2) = ‖v‖^2 := by
  rw [run_energy _ _ _ _ hu]
  rw [Finset.sum_eq_single 0]
  · simp [blank]
  · intro j _ hj
    simp [blank,hj]
  · simp

end PathPrinting.Comparison
