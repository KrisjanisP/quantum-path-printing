module

public import PathPrinting.Flags
public import PathPrinting.Hadamard
public import PathPrinting.Measurement
public import PathPrinting.Component

@[expose] public section
noncomputable section

namespace PathPrinting.Slots

open scoped PathPrinting.GraphFlow

variable {V A E D : Type} [Fintype V] [Fintype A] [Fintype E] [Fintype D]

def delta (b k : ℕ) (z : ℝ) : ℝ :=
  2*z^(2^k) + 4*((2:ℝ)^k-1)/2^b

def Layout.finiteState (L : Layout V A E D) (b k : ℕ) (h α z : ℝ)
    (T : Set V) (s : A → ℝ) : Space A E D :=
  (Comparison.run b z (Reflection.walkCLM (edgeProjector A E D) (L.vertexProjector h α T))
    (Comparison.hadamard b) k Comparison.blank (fun _ => false) 0) (start E D α s)

omit [Fintype V] in
theorem Layout.finiteState_norm_le [Nonempty A] (L : Layout V A E D)
    (b k : ℕ) (h α z : ℝ) (T : Set V) (s : A → ℝ)
    (hz : 0 ≤ z) (hz1 : z ≤ 1) (hs : ‖start E D α s‖ ≤ 1) :
    ‖L.finiteState b k h α z T s‖ ≤ 1 := by
  let U := Reflection.walkCLM (edgeProjector A E D) (L.vertexProjector h α T)
  have hr := Comparison.run_success b k z hz hz1 U 1 (Comparison.hadamard b)
    (Comparison.hadamard_zero_row b) (Comparison.hadamard_zero_col b)
  simp only [mul_one] at hr
  have hn := Geometric.roundedProduct_norm_le_one U (Reflection.walkCLM_norm_le _ _)
    (Geometric.dyadicWeight b z) (Geometric.dyadicWeight_bounds b z hz hz1) k
  change ‖(Comparison.run b z U (Comparison.hadamard b) k Comparison.blank (fun _ => false) 0) _‖ ≤ 1
  rw [hr]
  calc
    ‖(Geometric.roundedProduct U (Geometric.dyadicWeight b z) k) (start E D α s)‖ ≤
        ‖Geometric.roundedProduct U (Geometric.dyadicWeight b z) k‖ * ‖start E D α s‖ :=
          ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 := by nlinarith [norm_nonneg (Geometric.roundedProduct U (Geometric.dyadicWeight b z) k), norm_nonneg (start E D α s)]

omit [Fintype V] in
theorem Layout.finiteState_distance [Nonempty A] (L : Layout V A E D)
    (b k : ℕ) (h α z : ℝ) (T : Set V) (s : A → ℝ)
    (hz : 0 ≤ z) (hz1 : z < 1) (hs : ‖start E D α s‖ ≤ 1) :
    ‖L.state h α z T s - L.finiteState b k h α z T s‖ ≤ delta b k z := by
  let U := Reflection.walkCLM (edgeProjector A E D) (L.vertexProjector h α T)
  let W := Comparison.run b z U (Comparison.hadamard b) k Comparison.blank (fun _ => false) 0
  have he := Comparison.run_success_error b k z hz hz1 U (Reflection.walkCLM_norm_le _ _)
    (Comparison.hadamard b) (Comparison.hadamard_zero_row b) (Comparison.hadamard_zero_col b)
  change ‖(Geometric.inverseAverage z U - W) (start E D α s)‖ ≤ delta b k z
  calc
    ‖(Geometric.inverseAverage z U - W) (start E D α s)‖ ≤
        ‖Geometric.inverseAverage z U - W‖ * ‖start E D α s‖ :=
          ContinuousLinearMap.le_opNorm _ _
    _ ≤ delta b k z := by
      change ‖Geometric.inverseAverage z U - W‖ ≤ delta b k z at he
      nlinarith [norm_nonneg (Geometric.inverseAverage z U - W), norm_nonneg (start E D α s)]

omit [Fintype V] in
theorem Layout.finiteState_sq_error [Nonempty A] (L : Layout V A E D)
    (b k : ℕ) (h α z : ℝ) (T : Set V) (s : A → ℝ)
    (hz : 0 < z) (hz1 : z < 1) (hs : ‖start E D α s‖ ≤ 1) :
    |‖L.finiteState b k h α z T s‖^2 - ‖L.state h α z T s‖^2| ≤ 2*delta b k z := by
  have hf := L.finiteState_norm_le b k h α z T s (le_of_lt hz) (le_of_lt hz1) hs
  have hi : ‖L.state h α z T s‖ ≤ 1 := le_trans
    (Reflection.average_norm_le _ _ z (start E D α s) hz hz1) hs
  have hd := L.finiteState_distance b k h α z T s (le_of_lt hz) hz1 hs
  rw [show ‖L.finiteState b k h α z T s‖^2 - ‖L.state h α z T s‖^2 =
    (‖L.finiteState b k h α z T s‖ - ‖L.state h α z T s‖) *
      (‖L.finiteState b k h α z T s‖ + ‖L.state h α z T s‖) by ring,
    abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hn := abs_norm_sub_norm_le (L.finiteState b k h α z T s) (L.state h α z T s)
  rw [norm_sub_rev] at hn
  nlinarith [abs_nonneg (‖L.finiteState b k h α z T s‖ - ‖L.state h α z T s‖), norm_nonneg (L.state h α z T s), norm_nonneg (L.finiteState b k h α z T s)]

def Layout.finiteMinus (L : Layout V Bool E D) (b k : ℕ) (h J : ℝ) : Space Bool E D :=
  L.finiteState b k h scale (1-1/J) ∅ (signs (-1))

lemma signs_norm_le (s : ℝ) (hs : s = 1 ∨ s = -1) : ‖start E D scale (signs s)‖ ≤ 1 := by
  have h := start_norm_sq (E := E) (D := D) scale (signs s)
  have he : ‖start E D scale (signs s)‖^2 = 1 := by
    rcases hs with rfl | rfl <;>
      norm_num [scale_sq, Fintype.sum_bool, signs] at h ⊢ <;> exact h
  nlinarith [norm_nonneg (start E D scale (signs s))]

/-- The finite-stage one-pin reading, using the same clock as `oneReading`. -/
def Layout.finiteOneReading {G : SimpleGraph V} (L : Layout V Unit G.edgeSet D)
    (b k : ℕ) (H J : ℝ) (T : Set V) : ℝ :=
  ‖L.finiteState b k H 1 (1-1/J) T (fun _ => 1)‖^2

theorem Layout.finiteOneReading_error {G : SimpleGraph V} (L : Layout V Unit G.edgeSet D)
    (b k : ℕ) (H J : ℝ) (T : Set V) (hJ : 2 ≤ J) :
    |L.finiteOneReading b k H J T - L.oneReading H J T| ≤ 2*delta b k (1-1/J) := by
  have hs : ‖start G.edgeSet D 1 (fun _ : Unit => 1)‖ ≤ 1 := by
    have h := start_norm_sq (E := G.edgeSet) (D := D) 1 (fun _ : Unit => 1)
    simp at h
    rcases h with h | h <;> linarith
  exact L.finiteState_sq_error b k H 1 (1-1/J) T (fun _ => 1)
    (clock_z hJ).1 (clock_z hJ).2 hs

omit [Fintype V] in
theorem Layout.finiteTwoState_sq_error (L : Layout V Bool E D) (b k : ℕ)
    (h J s : ℝ) (hJ : 2 ≤ J) (hs : s = 1 ∨ s = -1) :
    |‖L.finiteState b k h scale (1-1/J) ∅ (signs s)‖^2 - ‖L.twoState h J s‖^2| ≤
      2*delta b k (1-1/J) :=
  L.finiteState_sq_error b k h scale (1-1/J) ∅ (signs s)
    (clock_z hJ).1 (clock_z hJ).2 (signs_norm_le s hs)

theorem Layout.finiteMinus_sample (L : Layout V Bool E D) (b k : ℕ) (c : V → ℝ) (h J : ℝ)
    (hh : 0 < h) (hJ : 2 ≤ J) (hv : L.Valid c h) (hc : ∀ v, 0 ≤ c v)
    (F : E → ℝ) (hF : Flow.Electric L.G (L.pin true) (L.pin false) F)
    (S : Set (Option E)) :
    |Events.outcome (edgeTag Bool E D) (L.finiteMinus b k h J) S - edgeLaw h F S| ≤
      2 * ‖L.twoState h J 1‖ + 2 * delta b k (1-1/J) := by
  have hs : ‖start E D scale (signs (-1))‖ ≤ 1 := signs_norm_le (-1) (Or.inr rfl)
  have hf := L.finiteState_norm_le b k h scale (1-1/J) ∅ (signs (-1))
    (le_of_lt (clock_z hJ).1) (le_of_lt (clock_z hJ).2) hs
  have hi : ‖L.twoState h J (-1)‖ ≤ 1 := le_trans
    (Reflection.average_norm_le _ _ _ _ (clock_z hJ).1 (clock_z hJ).2) hs
  have hd := L.finiteState_distance b k h scale (1-1/J) ∅ (signs (-1))
    (le_of_lt (clock_z hJ).1) (clock_z hJ).2 hs
  have he := Events.outcome_error (edgeTag Bool E D) (L.finiteMinus b k h J)
    (L.twoState h J (-1)) S hf hi
  have hl := L.sample c h J hh hJ hv hc F hF S
  rw [norm_sub_rev] at he
  change ‖L.twoState h J (-1) - L.finiteMinus b k h J‖ ≤ _ at hd
  have ht := abs_sub_le (Events.outcome (edgeTag Bool E D) (L.finiteMinus b k h J) S)
    (Events.outcome (edgeTag Bool E D) (L.twoState h J (-1)) S) (edgeLaw h F S)
  linarith

end PathPrinting.Slots
