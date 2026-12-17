module

public import PathPrinting.FiniteReading

@[expose] public section
noncomputable section
namespace PathPrinting.Comparison

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def spread (b : ℕ) (x : Fin (2^b) → H) := fun i =>
  ∑ j, hadamard b i j • x j

def switch {n : ℕ} (m k : ℕ) (U : H →L[ℝ] H) (x : Fin n → H) := fun j =>
  if j.val < m then (U^(2^k)) (x j) else x j

theorem spread_energy (b : ℕ) (x : Fin (2^b) → H) :
    (∑ i, ‖spread b x i‖^2) = ∑ i, ‖x i‖^2 := by
  simp only [← real_inner_self_eq_norm_sq, spread,
    sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  calc
    _ = ∑ j : Fin (2^b), ∑ k : Fin (2^b),
        (∑ i : Fin (2^b), hadamard b j i * hadamard b i k) *
          inner ℝ (x k) (x j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [hadamard_symm b j i]
      ring
    _ = _ := by
      simp only [hadamard_orthogonal]
      simp

theorem switch_energy {n : ℕ} (m k : ℕ) (U : H →L[ℝ] H) (hu : ∀ v, ‖U v‖ = ‖v‖)
    (x : Fin n → H) :
    (∑ i, ‖switch m k U x i‖^2) = ∑ i, ‖x i‖^2 := by
  have hp : ∀ (t : ℕ) (w : H), ‖(U^t) w‖ = ‖w‖ := by
    intro t
    induction t with
    | zero => intro w; simp
    | succ t ih => intro w; rw [pow_succ]; simp only [mul_apply_eq_comp, hu, ih]
  apply Finset.sum_congr rfl
  intro i _
  simp only [switch]
  split <;> simp_all

theorem spread_apply (b : ℕ) (x : Fin (2^b) → H →L[ℝ] H) (v : H)
    (i : Fin (2^b)) :
    spread b (fun j => x j v) i = mix (hadamard b) x i v := by
  simp [spread, mix, sum_apply, smul_apply]

theorem switch_apply {n : ℕ} (m k : ℕ) (U : H →L[ℝ] H)
    (x : Fin n → H →L[ℝ] H) (v : H) (i : Fin n) :
    switch m k U (fun j => x j v) i = gate m k U x i v := by
  by_cases h : i.val < m <;> simp [switch, gate, h, mul_apply_eq_comp]

theorem mix_energy (b : ℕ) (x : Fin (2^b) → H →L[ℝ] H) (v : H) :
    (∑ i, ‖(mix (hadamard b) x i) v‖^2) = ∑ i, ‖x i v‖^2 := by
  simpa only [spread_apply] using spread_energy b (fun i => x i v)

theorem gate_energy {n : ℕ} (m k : ℕ) (U : H →L[ℝ] H) (hu : ∀ v, ‖U v‖ = ‖v‖)
    (x : Fin n → H →L[ℝ] H) (v : H) :
    (∑ i, ‖(gate m k U x i) v‖^2) = ∑ i, ‖x i v‖^2 := by
  simpa only [switch_apply] using switch_energy m k U hu (fun i => x i v)

end PathPrinting.Comparison
