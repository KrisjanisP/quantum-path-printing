module

public import PathPrinting.Adversary

@[expose] public section
noncomputable section
namespace PathPrinting.Adversary

variable {X D I A H : Type} [Fintype X] [Fintype D] [Fintype I] [NormedAddCommGroup H]
    {b : ℕ} {L : ℝ} {e : X × D ≃ X × D} {O : X → I → A} {fee : X × D → I → ℝ}

/-- Local weights for an equiprobable choice d at input x. The permutation
reindexes the other endpoint, including its inverse choice. -/
structure Tariff (O : X → I → A) (e : X × D ≃ X × D) (fee : X × D → I → ℝ)
    (L : ℝ) (b : ℕ) : Prop where
  nonneg : ∀ z i, 0 ≤ fee z i
  sum : ∀ x i, ∑ d, fee (x,d) i ≤ L
  product : ∀ z i, O z.1 i ≠ O (e z).1 i → (b:ℝ) ≤ fee z i * fee (e z) i

private theorem cross_bound {x y a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hp : (b:ℝ) ≤ a*c) :
    2*Real.sqrt b * Real.sqrt (x^2*y^2) ≤ a*x^2 + c*y^2 := by
  have h : Real.sqrt b * Real.sqrt (x^2*y^2) ≤
      Real.sqrt (a*x^2) * Real.sqrt (c*y^2) := by
    rw [← Real.sqrt_mul (by positivity),← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    rw [show a*x^2*(c*y^2) = a*c*(x^2*y^2) by ring]
    exact mul_le_mul_of_nonneg_right hp (by positivity)
  nlinarith [sq_nonneg (Real.sqrt (a*x^2)-Real.sqrt (c*y^2)),
    Real.sq_sqrt (show 0 ≤ a*x^2 by positivity),
    Real.sq_sqrt (show 0 ≤ c*y^2 by positivity)]

def bill (fee : X × D → I → ℝ) (v : X → I → H) (z : X × D) : ℝ :=
  ∑ i, fee z i * ‖v z.1 i‖^2

namespace Tariff
variable (f : Tariff O e fee L b)
include f

theorem bill_sum (v : X → I → H) (hv : ∀ x, ∑ i, ‖v x i‖^2 = 1) :
    ∑ z, bill fee v z ≤ (Fintype.card X:ℝ)*L := by
  rw [Fintype.sum_prod_type]
  apply le_trans _ (show ∑ _x : X, L ≤ (Fintype.card X:ℝ)*L by simp)
  refine Finset.sum_le_sum fun x _ => ?_
  unfold bill
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ i, L*‖v x i‖^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      dsimp only
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (f.sum _ _) (sq_nonneg _)
    _ = _ := by rw [← Finset.mul_sum,hv,mul_one]

omit [Fintype X] in
theorem pair_cost (v : ℕ → X → I → H) (t : ℕ) (z : X × D) :
    2*Real.sqrt b * queryCost (fun z => O z.1) (fun z => O (e z).1)
      (fun t z => v t z.1) (fun t z => v t (e z).1) t z ≤
        bill fee (v t) z + bill fee (v t) (e z) := by
  classical
  unfold queryCost bill
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) ?_)
  · intro i hi
    exact cross_bound (f.nonneg _ _) (f.nonneg _ _) (f.product z i (Finset.mem_filter.mp hi).2)
  · intro i _ _
    exact add_nonneg (mul_nonneg (f.nonneg _ _) (sq_nonneg _))
      (mul_nonneg (f.nonneg _ _) (sq_nonneg _))

theorem mean_cost [Nonempty X] [Nonempty D] (hb : 0 < b) (v : ℕ → X → I → H)
    (t : ℕ) (hv : ∀ x, ∑ i, ‖v t x i‖^2 = 1) :
    meanCost (fun _ => (Fintype.card (X × D):ℝ)⁻¹) (fun z => O z.1) (fun z => O (e z).1)
      (fun k z => v k z.1) (fun k z => v k (e z).1) t ≤ L/((Fintype.card D:ℝ)*Real.sqrt b) := by
  have hs := Finset.sum_le_sum (s := Finset.univ) fun z _ => f.pair_cost v t z
  rw [← Finset.mul_sum,Finset.sum_add_distrib,e.sum_comp] at hs
  have hx : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  have hd : (0:ℝ) < Fintype.card D := by exact_mod_cast Fintype.card_pos
  rw [meanCost,← Finset.mul_sum,Fintype.card_prod,Nat.cast_mul,
    inv_mul_le_iff₀ (by positivity),← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hs hd.le,mul_le_mul_of_nonneg_right (f.bill_sum _ hv) hd.le]

end Tariff
end PathPrinting.Adversary
