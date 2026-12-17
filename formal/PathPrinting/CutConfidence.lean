module

public import PathPrinting.Diameter
public import PathPrinting.Stride

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan

open Hash SeedWalk ProbabilityTheory MeasureTheory
variable {V : Type} [Fintype V] {G : SimpleGraph V} (Q : CutPlan G)

lemma risk_le (hQ : Q.Valid) (hL : 10 ≤ Q.L) (a : ℕ)
    (ha : 2*Q.tests*(Fintype.card V)^a ≤ Q.N^Q.L) :
    16/15 * Q.risk ≤ 1 / (Fintype.card V:ℝ)^a := by
  have hn : (0:ℝ) < Fintype.card V := by
    let _ : Nonempty V := ⟨Q.source⟩
    positivity
  have hN : (0:ℝ) < Q.N := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hQ.base
  have h : (2:ℝ)*Q.tests*(Fintype.card V:ℝ)^a ≤ (Q.N:ℝ)^Q.L := by exact_mod_cast ha
  apply le_trans (b := 16/15 * (Q.tests * (1/(Q.N:ℝ)^Q.L)))
  · unfold risk
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (tail_le _ _ hQ.base hL) (Nat.cast_nonneg _)) (by norm_num)
  · field_simp
    linarith [show (0:ℝ) ≤ (Q.N:ℝ)^Q.L by positivity]

variable {u z : ℕ} (e : Torus u ≃ Seed Q.r × Bits z)
  [MeasurableSpace (Coins u (spacing Q.N) Q.L)]
  [MeasurableSingletonClass (Coins u (spacing Q.N) Q.L)]

theorem confident (hQ : Q.Valid) (hL : 10 ≤ Q.L) (a : ℕ)
    (ha : 2*Q.tests*(Fintype.card V)^a ≤ Q.N^Q.L) :
    let μ := uniformOn (Set.univ : Set (Coins u (spacing Q.N) Q.L))
    let S := Q.survive e (spacing Q.N)
    15/16 ≤ μ.real S ∧
      μ.real (S ∩ Q.breach e (spacing Q.N)) / μ.real S ≤ 1/(Fintype.card V:ℝ)^a := by
  obtain ⟨hs,hf⟩ := Q.diameter e hQ (spacing_le _ (lt_of_lt_of_le (by decide : 0 < 2) hQ.base))
  exact ⟨hs,hf.trans (Q.risk_le hQ hL a ha)⟩

end PathPrinting.Forest.CutPlan
