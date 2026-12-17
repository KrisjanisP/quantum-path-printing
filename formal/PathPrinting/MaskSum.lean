module

public import PathPrinting.MaskRemain

@[expose] public section
namespace PathPrinting.Blocks.Thin
open Finset

theorem length_sum {I : Type} {f : I → ℕ} {l A B X d : ℕ} {r : ℝ}
    (hr : r ∈ Set.Icc (1/2:ℝ) 1) (hx : 1 ≤ r^l*X) (s : Finset I)
    (hs : ∀ i ∈ s, f i < l)
    (hc : ∀ j < l, r^(j+1)*(s.filter (fun i => f i = j)).card ≤ ((A:ℝ)+2*r^j*d)*B*A) :
    s.card ≤ l*((A*X+4*d)*B*A) := by
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr.1
  have hb (j : ℕ) (hj : j < l) : (s.filter (fun i => f i = j)).card ≤ (A*X+4*d)*B*A := by
    have hp : r^l ≤ r^(j+1) := pow_le_pow_of_le_one hr0.le hr.2 (Nat.succ_le_of_lt hj)
    have hxj : 1 ≤ r^(j+1)*X := hx.trans (mul_le_mul_of_nonneg_right hp (by positivity))
    have ha : (A:ℝ) ≤ r^(j+1)*((A:ℝ)*X) := calc
      (A:ℝ) = 1*A := by ring
      _ ≤ (r^(j+1)*X)*A := mul_le_mul_of_nonneg_right hxj (by positivity)
      _ = r^(j+1)*((A:ℝ)*X) := by ring
    have htwo : 2 ≤ 4*r := by linarith [hr.1]
    have hd : 2*r^j*d ≤ r^(j+1)*(4*(d:ℝ)) := calc
      2*r^j*d ≤ (4*r)*r^j*d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htwo (by positivity))
          (by positivity)
      _ = r^(j+1)*(4*(d:ℝ)) := by rw [pow_succ]; ring
    have hbound : ((s.filter (fun i => f i = j)).card:ℝ) ≤ ((A:ℝ)*X+4*d)*B*A := by
      refine le_of_mul_le_mul_left ?_ (pow_pos hr0 (j+1))
      calc
        _ ≤ ((A:ℝ)+2*r^j*d)*B*A := hc j hj
        _ ≤ (r^(j+1)*((A:ℝ)*X)+r^(j+1)*(4*d))*B*A :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add ha hd)
            (by positivity)) (by positivity)
        _ = _ := by ring
    exact_mod_cast hbound
  calc
    s.card = ∑ j ∈ range l, (s.filter (fun i => f i = j)).card :=
      card_eq_sum_card_fiberwise (s:=s) (t:=range l) (f:=f) fun i hi => mem_range.mpr (hs i hi)
    _ ≤ ∑ _j ∈ range l, (A*X+4*d)*B*A :=
      sum_le_sum fun j hj => hb j (mem_range.mp hj)
    _ = _ := by simp

end PathPrinting.Blocks.Thin
