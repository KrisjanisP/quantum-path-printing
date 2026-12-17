module

public import PathPrinting.Spans
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

namespace PathPrinting.Locality

open scoped BigOperators

theorem span_length {n : ℕ} (s : Finset (Span n)) (hs : Separate s) :
    ∑ I ∈ s, I.len ≤ n := by
  classical
  have hd : (s : Set (Span n)).PairwiseDisjoint (fun I => Finset.Ico I.left I.right) := by
    intro I hI J hJ hIJ
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hx' := Finset.mem_Ico.mp hx
    have hy' := Finset.mem_Ico.mp hy
    rcases hs I hI J hJ hIJ with h | h <;> omega
  have hsub : s.biUnion (fun I => Finset.Ico I.left I.right) ⊆ Finset.range n := by
    intro x hx
    obtain ⟨I, hI, hx⟩ := Finset.mem_biUnion.mp hx
    have hx' := Finset.mem_Ico.mp hx
    exact Finset.mem_range.mpr (lt_of_lt_of_le hx'.2 I.bound)
  calc
    ∑ I ∈ s, I.len = (s.biUnion (fun I => Finset.Ico I.left I.right)).card := by
      rw [Finset.card_biUnion hd]
      simp [Span.len, Nat.card_Ico]
    _ ≤ (Finset.range n).card := Finset.card_le_card hsub
    _ = n := Finset.card_range n

theorem span_cost {n : ℕ} (s : Finset (Span n)) (hs : Separate s)
    (m : Span n → ℝ) (hm : ∀ I, 0 ≤ m I) {W : ℝ}
    (hw : ∑ I ∈ s, m I ≤ W) :
    (∑ I ∈ s, Real.sqrt (I.len * m I)) ≤ Real.sqrt n * Real.sqrt W := by
  have hl : (∑ I ∈ s, (I.len : ℝ)) ≤ n := by
    exact_mod_cast span_length s hs
  calc
    ∑ I ∈ s, Real.sqrt (I.len * m I) =
        ∑ I ∈ s, Real.sqrt (I.len : ℝ) * Real.sqrt (m I) := by
          apply Finset.sum_congr rfl
          intro I _
          exact Real.sqrt_mul (Nat.cast_nonneg I.len) (m I)
    _ ≤ Real.sqrt (∑ I ∈ s, (I.len : ℝ)) * Real.sqrt (∑ I ∈ s, m I) :=
      Real.sum_sqrt_mul_sqrt_le s (fun I => Nat.cast_nonneg I.len) hm
    _ ≤ Real.sqrt n * Real.sqrt W :=
      mul_le_mul (Real.sqrt_le_sqrt hl) (Real.sqrt_le_sqrt hw)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end PathPrinting.Locality
