module

public import PathPrinting.CrossShort
public import PathPrinting.Decisions

@[expose] public section
namespace PathPrinting.Blocks
open SimpleGraph GraphFlow
variable {V : Type*} [Fintype V] {G D : SimpleGraph V} {s t x y : V}
    {w : ℕ} {B : ℝ}

/-- The measured first half-crossing, scaled by 4B, covers the true
distance. The lower bound uses the inherited rank promise. -/
theorem Bounded.scale (hw : Bounded (core G s t) w) (hd : D ≤ G)
    (hx : OnRoute G s t x) (hy : OnRoute G s t y) (hB : (w:ℝ)+1 ≤ B)
    (hne : x ≠ y) (hr : D.Reachable x y) (e : ℕ → ℝ)
    (he : ∀ i, Accurate D x y ((2:ℝ)^i) (1/25) (e i)) :
    ∃ i, 1/2 ≤ e i ∧ (∀ j < i, e j < 1/2) ∧
      (D.dist x y : ℝ) ≤ 4*B*2^i ∧ 4*B*2^i ≤ 16*B*D.dist x y := by
  obtain ⟨R,hR,hu,hl⟩ := hw.distance hd hx hy hne hr
  obtain ⟨i,hi,hprev,hlo,hhi⟩ := Decisions.first_crossing R e hR.1.le
    (fun j => ((he j).1 R hR).trans_lt (by norm_num))
  have hb : 0 < B := lt_of_lt_of_le (by positivity) hB
  have hp : (1:ℝ) ≤ D.dist x y := by
    have ht : 0 < D.dist x y := Nat.cast_pos.mp (hR.1.trans_le hu)
    exact_mod_cast (show 1 ≤ D.dist x y from ht)
  refine ⟨i,hi,hprev,?_,?_⟩
  · have h₁ := hl.trans (mul_le_mul_of_nonneg_right hB hR.1.le)
    have h₂ := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hlo) hb.le
    linarith [mul_pos hb hR.1]
  · have h₁ := hhi.trans (mul_le_mul_of_nonneg_left (max_le hp hu) (by norm_num))
    linarith [mul_le_mul_of_nonneg_left h₁ hb.le]

end PathPrinting.Blocks
