module

public import PathPrinting.ControllerCell
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open scoped Classical

/-- A length and its bits fit in twice the maximum length. -/
theorem buffer_card (b : ℕ) : Fintype.card (Buffer b) ≤ 2^(2*b) := by
  classical
  rw [Fintype.card_sigma]
  calc
    ∑ i : Fin (b+1), Fintype.card (Fin i.val → Bool) ≤ (b+1) * 2^b := by
      simpa using (Finset.sum_le_card_nsmul Finset.univ
        (fun i : Fin (b+1) => Fintype.card (Fin i.val → Bool)) (2^b) (by
          intro i _
          simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          exact Nat.pow_le_pow_right (by omega) (by omega)))
    _ ≤ 2^b * 2^b := Nat.mul_le_mul_right _ (by
      have := Nat.lt_pow_self (n := b) (a := 2) (by omega)
      omega)
    _ = 2^(2*b) := by rw [← pow_add]; congr 1; omega

theorem cell_card (V : Type) [Fintype V] (lim : Limits) (B u b : ℕ)
    (hv : Fintype.card V ≤ 2^u) (hb : B < 2^b) :
    Fintype.card (Option (Cell V lim B)) ≤ 2^(2 + u + 3*lim.size + b) := by
  classical
  have hs : lim.size + 1 ≤ 2^lim.size := by
    have := Nat.lt_pow_self (n := lim.size) (a := 2) (by omega)
    omega
  have hB : B + 1 ≤ 2^b := by omega
  have hc : Fintype.card (Cell V lim B) ≤
      2 * 2^u * 2^lim.size * 2^(2*lim.size) * 2^b := by
    simp only [Cell, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    simpa only [mul_assoc] using
      Nat.mul_le_mul_left 2 (Nat.mul_le_mul hv (Nat.mul_le_mul hs
        (Nat.mul_le_mul (buffer_card lim.size) hB)))
  have hp : 1 ≤ 2 * 2^u * 2^lim.size * 2^(2*lim.size) * 2^b :=
    Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [Fintype.card_option]
  calc
    Fintype.card (Cell V lim B) + 1 ≤
        2 * (2 * 2^u * 2^lim.size * 2^(2*lim.size) * 2^b) := by omega
    _ = 2^(2 + u + 3*lim.size + b) := by
      have he : 2 + u + 3*lim.size + b =
          1 + (1 + u + lim.size + 2*lim.size + b) := by omega
      rw [he]
      simp only [pow_add, pow_one]

end PathPrinting.Forest.CutPlan
