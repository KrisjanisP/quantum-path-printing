module

public import PathPrinting.RegisterBits

@[expose] public section
noncomputable section
namespace PathPrinting.Scribe

theorem office_card (A S : Type) [Fintype A] [Fintype S]
    {k f a s i j : ℕ} (hA : Fintype.card A ≤ 2^a)
    (hS : Fintype.card S ≤ 2^s) (hk : k < 2^i) (hf : f < 2^j) :
    Fintype.card (Fin (k+1) × Option (A × Bool × Fin (f+1) × S)) ≤
      2^(i + 2 + a + j + s) := by
  classical
  have hp : 1 ≤ 2^a * 2 * 2^j * 2^s :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hc : Fintype.card (A × Bool × Fin (f+1) × S) ≤
      2^a * 2 * 2^j * 2^s := by
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    simpa only [mul_assoc] using (Nat.mul_le_mul hA (Nat.mul_le_mul (le_refl 2)
      (Nat.mul_le_mul (by omega : f + 1 ≤ 2^j) hS)))
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
  calc
    (k+1) * (Fintype.card (A × Bool × Fin (f+1) × S) + 1) ≤
        2^i * (2 * (2^a * 2 * 2^j * 2^s)) :=
      Nat.mul_le_mul (by omega) (by omega)
    _ = 2^(i + 2 + a + j + s) := by
      simp only [pow_add, pow_succ]
      ring

theorem phase_card {I : Type} [Fintype I] (R : I → Type)
    [∀ i, Fintype (R i)] {b c : ℕ}
    (hi : Fintype.card I ≤ 2^b)
    (hr : ∀ i, Fintype.card (R i) ≤ 2^c) :
    Fintype.card (Option (Σ i, R i)) ≤ 2^(1+b+c) := by
  classical
  have hc : Fintype.card (Σ i, R i) ≤ 2^b * 2^c := by
    rw [Fintype.card_sigma]
    calc
      ∑ i, Fintype.card (R i) ≤ Fintype.card I * 2^c := by
        simpa using (Finset.sum_le_card_nsmul Finset.univ
          (fun i : I => Fintype.card (R i)) (2^c) (by
            intro i _
            exact hr i))
      _ ≤ 2^b * 2^c := Nat.mul_le_mul_right _ hi
  have hp : 1 ≤ 2^b * 2^c := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [Fintype.card_option]
  calc
    Fintype.card (Σ i, R i) + 1 ≤ 2 * (2^b * 2^c) := by omega
    _ = 2^(1+b+c) := by simp only [pow_add, pow_one]; ring

end PathPrinting.Scribe
