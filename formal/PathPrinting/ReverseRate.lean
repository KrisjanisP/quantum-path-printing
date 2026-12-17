module

public import PathPrinting.ReverseCut
public import PathPrinting.RivalCost

@[expose] public section
noncomputable section
namespace PathPrinting.Hidden.Segment
variable {r : ℕ}

/-- Insertion candidates determine both cuts; removal candidates fix one.
The arguments s,t are positions in increasing order. -/
def heavy (s t : ℕ) (d : Cuts r) : ℝ :=
  (if s = lo d ∧ t = hi d then 1 else 0) +
  (if s = lo d+1 ∧ t = hi d+1 then 1 else 0)

def light (s t : ℕ) (d : Cuts r) : ℝ :=
  (if s = lo d then 1 else 0) + (if t = hi d+1 then 1 else 0)

def tariff (s t : ℕ) (d : Cuts r) : ℝ := r * heavy s t d + light s t d

theorem heavy_nonneg (s t : ℕ) (d : Cuts r) : 0 ≤ heavy s t d := by
  unfold heavy
  split_ifs <;> norm_num

theorem light_nonneg (s t : ℕ) (d : Cuts r) : 0 ≤ light s t d := by
  unfold light
  split_ifs <;> norm_num

theorem tariff_nonneg (s t : ℕ) (d : Cuts r) : 0 ≤ tariff s t d :=
  add_nonneg (mul_nonneg (Nat.cast_nonneg _) (heavy_nonneg _ _ _)) (light_nonneg _ _ _)

private theorem single {X : Type} [Fintype X] (q : X → Prop) [DecidablePred q]
    (h : ∀ a b, q a → q b → a = b) : (∑ a, if q a then (1:ℝ) else 0) ≤ 1 := by
  rw [Finset.sum_boole]
  have hl : (Finset.univ.filter q).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb => h a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  exact_mod_cast hl

theorem heavy_sum (r s t : ℕ) : ∑ d : Cuts r, heavy s t d ≤ 2 := by
  unfold heavy lo hi
  rw [Finset.sum_add_distrib,show (2:ℝ) = 1+1 by norm_num]
  apply add_le_add
  all_goals
    apply single
    intro a b ha hb
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem light_sum (r s t : ℕ) : ∑ d : Cuts r, light s t d ≤ 2*(r:ℝ) := by
  unfold light lo hi
  rw [Finset.sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_prod_type,two_mul (r:ℝ)]
  apply add_le_add
  · rw [Finset.sum_comm]
    apply le_trans _ (show ∑ _ : Fin r, (1:ℝ) ≤ r by simp)
    refine Finset.sum_le_sum fun _ _ => ?_
    exact single _ (fun i j hi hj => Fin.ext (hi.symm.trans hj))
  · apply le_trans _ (show ∑ _ : Fin r, (1:ℝ) ≤ r by simp)
    refine Finset.sum_le_sum fun _ _ => ?_
    apply single
    intro a b ha hb
    dsimp only at ha hb
    exact Fin.ext (by omega)

theorem tariff_sum (r s t : ℕ) : ∑ d : Cuts r, tariff s t d ≤ 4*(r:ℝ) := by
  unfold tariff
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  linarith [mul_le_mul_of_nonneg_left (heavy_sum r s t) (Nat.cast_nonneg (α := ℝ) r),
    light_sum r s t]

end PathPrinting.Hidden.Segment
