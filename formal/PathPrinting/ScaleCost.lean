module

public import PathPrinting.Doubling
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

noncomputable section

namespace PathPrinting.Forest

variable {b : ℕ}

def chosenScale (e : Fin (b+1) → ℝ) : ℕ := 2 * 2^(crossing e).val

def prefixWork (e : Fin (b+1) → ℝ) (w : Fin (b+1) → ℕ) : ℕ :=
  ∑ i ∈ Finset.Iic (crossing e), w i

theorem scale_work (e : Fin (b+1) → ℝ) (w : Fin (b+1) → ℕ)
    (d : ℕ) (W P : ℝ) (hd : 1 ≤ d) (hcap : 2*d ≤ 2^b)
    (hW : 0 ≤ W) (hP : 0 ≤ P)
    (he : ∀ i, |e i - (2:ℝ)^i.val / ((2:ℝ)^i.val + d)| < 1/24)
    (hw : ∀ i, (w i : ℝ) ≤ P * Real.sqrt ((2:ℝ)^i.val * W)) :
    1/2 ≤ e (crossing e) ∧ (∀ j < crossing e, e j < 1/2) ∧
      d ≤ chosenScale e ∧ chosenScale e ≤ 8*d ∧
      (prefixWork e w : ℝ) ≤ (b+1:ℕ) * P * Real.sqrt (4*d*W) := by
  classical
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hcap' : (2:ℝ)*(d:ℝ) ≤ (2:ℝ)^b := by exact_mod_cast hcap
  obtain ⟨hc, hp, hlo, hhi⟩ := crossing_spec e d hd' hcap' he
  have hscaleLo : (d:ℝ) ≤ (chosenScale e : ℝ) := by
    simp only [chosenScale, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    linarith
  have hscaleHi : (chosenScale e : ℝ) ≤ 8*(d:ℝ) := by
    simp only [chosenScale, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    linarith
  have hloN : d ≤ chosenScale e := by exact_mod_cast hscaleLo
  have hhiN : chosenScale e ≤ 8*d := by exact_mod_cast hscaleHi
  refine ⟨hc, hp, hloN, hhiN, ?_⟩
  have hpoint : ∀ i ∈ Finset.Iic (crossing e),
      (w i : ℝ) ≤ P * Real.sqrt (4*d*W) := by
    intro i hi
    have hiFin : i ≤ crossing e := Finset.mem_Iic.mp hi
    have hi' : i.val ≤ (crossing e).val := hiFin
    have hpow : (2:ℝ)^i.val ≤ (2:ℝ)^(crossing e).val :=
      pow_le_pow_right₀ (by norm_num) hi'
    have harg : (2:ℝ)^i.val * W ≤ 4*d*W :=
      mul_le_mul_of_nonneg_right (hpow.trans hhi) hW
    exact (hw i).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt harg) hP)
  have hcard : (Finset.Iic (crossing e)).card ≤ b+1 := by
    calc
      _ ≤ (Finset.univ : Finset (Fin (b+1))).card := Finset.card_le_card (Finset.subset_univ _)
      _ = b+1 := by simp
  have hterm : 0 ≤ P * Real.sqrt (4*d*W) := mul_nonneg hP (Real.sqrt_nonneg _)
  calc
    (prefixWork e w : ℝ) = ∑ i ∈ Finset.Iic (crossing e), (w i : ℝ) := by
      simp [prefixWork]
    _ ≤ ∑ _i ∈ Finset.Iic (crossing e), P * Real.sqrt (4*d*W) :=
      Finset.sum_le_sum hpoint
    _ = ((Finset.Iic (crossing e)).card : ℝ) * (P * Real.sqrt (4*d*W)) := by simp
    _ ≤ (b+1:ℕ) * P * Real.sqrt (4*d*W) := by
      have hh : ((Finset.Iic (crossing e)).card : ℝ) ≤ ((b+1:ℕ) : ℝ) := by
        exact_mod_cast hcard
      nlinarith

theorem prefixWork_le (e : Fin (b+1) → ℝ) (w : Fin (b+1) → ℕ)
    (M : ℕ) (hw : ∀ i, w i ≤ M) : prefixWork e w ≤ (b+1)*M := by
  classical
  calc
    prefixWork e w ≤ ∑ _i ∈ Finset.Iic (crossing e), M := by
      apply Finset.sum_le_sum
      intro i hi
      exact hw i
    _ = (Finset.Iic (crossing e)).card * M := by simp
    _ ≤ (b+1)*M := Nat.mul_le_mul_right M (by
      calc
        _ ≤ (Finset.univ : Finset (Fin (b+1))).card := Finset.card_le_card (Finset.subset_univ _)
        _ = b+1 := by simp)

end PathPrinting.Forest
